// Semagram's public site. Every page works without this script; it only adds the library's
// filter, the figure's highlighting, copy buttons and the contents list's current place.

(() => {
  const $ = (sel, root = document) => root.querySelector(sel);
  const $$ = (sel, root = document) => [...root.querySelectorAll(sel)];

  // ------------------------------------------------------------ the library's filter

  // Within a facet (two fields, say) an entry needs any of the picked values; across facets, all.

  const form = $(".filters");
  if (form) {
    form.hidden = false;
    const q = $("#q", form);
    const sort = $("#sort", form);
    const facets = $(".facets", form);
    const entries = $$(".entry");
    entries.forEach((li, i) => (li.dataset.order = i));
    const groups = $$(".group");
    const empty = $(".empty");
    const status = $(".filter-status", form);
    const picked = { level: new Set(), field: new Set() };
    const tags = new Map(); // facet -> Set of tag slugs

    const facetOf = (slug) => $(`[data-tag="${CSS.escape(slug)}"]`)?.dataset.facet || slug;
    const toggleTag = (slug, facet = facetOf(slug)) => {
      if (!tags.has(facet)) tags.set(facet, new Set());
      const set = tags.get(facet);
      if (set.has(slug)) set.delete(slug);
      else set.add(slug);
      if (!set.size) tags.delete(facet);
    };
    const pickedTags = () => [...tags.values()].flatMap((s) => [...s]);

    const params = new URLSearchParams(location.search);
    q.value = params.get("q") || "";
    sort.value = params.get("sort") || "rank";
    for (const key of ["level", "field"]) {
      for (const v of (params.get(key) || "").split(",").filter(Boolean)) picked[key].add(v);
    }
    for (const slug of (params.get("tag") || "").split(",").filter(Boolean)) toggleTag(slug);
    const folded = new Set(["problem", "importance"]);
    if (picked.level.size || picked.field.size || [...tags.keys()].some((f) => !folded.has(f))) facets.open = true;

    const press = () => {
      for (const b of $$("button[data-level]", form)) b.setAttribute("aria-pressed", picked.level.has(b.dataset.level));
      for (const b of $$("button[data-field]", form)) b.setAttribute("aria-pressed", picked.field.has(b.dataset.field));
      const on = new Set(pickedTags());
      for (const b of $$("button[data-tag]", form)) b.setAttribute("aria-pressed", on.has(b.dataset.tag));
      for (const a of $$(".entry a.tag")) a.classList.toggle("on", on.has(a.dataset.tag));
    };

    const order = {
      rank: (a, b) => a.dataset.order - b.dataset.order,
      new: (a, b) => b.dataset.published.localeCompare(a.dataset.published) || a.dataset.order - b.dataset.order,
      size: (a, b) => b.dataset.size - a.dataset.size || a.dataset.order - b.dataset.order,
      az: (a, b) => $(".entry-title", a).textContent.localeCompare($(".entry-title", b).textContent),
    };

    const arrange = () => {
      for (const list of $$(".entries")) {
        for (const li of $$(":scope > .entry", list).sort(order[sort.value] || order.rank)) list.append(li);
      }
    };

    const apply = () => {
      const words = q.value.toLowerCase().split(/\s+/).filter(Boolean);
      let shown = 0;
      for (const li of entries) {
        const fields = li.dataset.fields.split(" ");
        const own = li.dataset.tags.split(" ");
        const ok =
          (!picked.level.size || picked.level.has(li.dataset.level)) &&
          (!picked.field.size || fields.some((f) => picked.field.has(f))) &&
          [...tags.values()].every((set) => own.some((t) => set.has(t))) &&
          words.every((w) => li.dataset.search.includes(w));
        li.hidden = !ok;
        shown += ok ? 1 : 0;
      }
      for (const g of groups) {
        const n = $$(".entry:not([hidden])", g).length;
        g.hidden = n === 0;
        $(".count", g).textContent = n;
      }
      empty.hidden = shown > 0;
      const filtering = words.length || picked.level.size || picked.field.size || tags.size;
      status.replaceChildren();
      if (filtering) {
        const clear = document.createElement("button");
        clear.type = "button";
        clear.className = "clear";
        clear.textContent = "Clear";
        status.append(`${shown} of ${entries.length} entries `, clear);
      }

      const next = new URLSearchParams();
      if (q.value) next.set("q", q.value);
      if (picked.level.size) next.set("level", [...picked.level].join(","));
      if (picked.field.size) next.set("field", [...picked.field].join(","));
      if (tags.size) next.set("tag", pickedTags().join(","));
      if (sort.value !== "rank") next.set("sort", sort.value);
      const query = next.toString();
      history.replaceState(null, "", query ? `?${query}` : location.pathname);
    };

    const update = () => {
      press();
      apply();
    };

    form.addEventListener("click", (ev) => {
      if (ev.target.closest("button.clear")) {
        q.value = "";
        picked.level.clear();
        picked.field.clear();
        tags.clear();
        return update();
      }
      const b = ev.target.closest("button[data-level], button[data-field], button[data-tag]");
      if (!b) return;
      if (b.dataset.tag) toggleTag(b.dataset.tag, b.dataset.facet);
      else {
        const [set, key] = b.dataset.level ? [picked.level, b.dataset.level] : [picked.field, b.dataset.field];
        if (set.has(key)) set.delete(key);
        else set.add(key);
      }
      update();
    });
    // A tag on an entry filters the list in place, rather than reloading the page.
    for (const list of $$(".entries")) {
      list.addEventListener("click", (ev) => {
        const a = ev.target.closest("a.tag[data-tag]");
        if (!a || ev.ctrlKey || ev.metaKey || ev.shiftKey) return;
        ev.preventDefault();
        toggleTag(a.dataset.tag, a.dataset.facet);
        update();
        form.scrollIntoView({ behavior: "smooth", block: "start" });
      });
    }
    sort.addEventListener("change", () => {
      arrange();
      apply();
    });
    form.addEventListener("submit", (ev) => ev.preventDefault());
    q.addEventListener("input", apply);
    arrange();
    document.addEventListener("keydown", (ev) => {
      if (ev.key === "/" && document.activeElement !== q && !ev.ctrlKey && !ev.metaKey) {
        ev.preventDefault();
        q.focus();
      }
    });
    press();
    apply();
  }

  // ------------------------------------------------------------ the figure

  const svg = $(".semagram-figure");
  if (svg) {
    // On a narrow screen the figure keeps its size and scrolls; start at its middle, where the
    // claim usually is, rather than at its left edge.
    const frame = svg.parentElement;
    frame.scrollLeft = (frame.scrollWidth - frame.clientWidth) / 2;

    const nodes = $$(".node", svg);
    const edges = $$(".edge", svg);
    const steps = $$(".steps li[data-nodes]");

    const light = (ids) => {
      svg.classList.toggle("dim", Boolean(ids));
      for (const n of nodes) n.classList.toggle("lit", Boolean(ids) && ids.has(n.dataset.node));
      for (const e of edges) {
        e.classList.toggle("lit", Boolean(ids) && ids.has(e.dataset.from) && ids.has(e.dataset.to));
      }
    };

    for (const li of steps) {
      const ids = new Set(li.dataset.nodes.split(" "));
      li.addEventListener("mouseenter", () => light(ids));
      li.addEventListener("mouseleave", () => light(null));
    }

    for (const g of nodes) {
      const id = g.dataset.node;
      const near = new Set([id]);
      for (const e of edges) {
        if (e.dataset.from === id) near.add(e.dataset.to);
        if (e.dataset.to === id) near.add(e.dataset.from);
      }
      const on = () => {
        light(near);
        for (const li of steps) li.classList.toggle("uses-node", li.dataset.nodes.split(" ").includes(id));
      };
      const off = () => {
        light(null);
        for (const li of steps) li.classList.remove("uses-node");
      };
      g.addEventListener("mouseenter", on);
      g.addEventListener("mouseleave", off);
      g.addEventListener("focus", on);
      g.addEventListener("blur", off);
    }

    // A part named in a step: show it in the figure rather than in the text version.
    document.addEventListener("click", (ev) => {
      const chip = ev.target.closest(".steps .chip[data-node]");
      if (!chip) return;
      ev.preventDefault();
      $("#figure").scrollIntoView({ behavior: "smooth", block: "center" });
      light(new Set([chip.dataset.node]));
      setTimeout(() => light(null), 2000);
    });
  }

  // ------------------------------------------------------------ copy buttons

  document.addEventListener("click", async (ev) => {
    const button = ev.target.closest("button.copy");
    if (!button) return;
    const target = $(button.dataset.copy);
    try {
      await navigator.clipboard.writeText(target.textContent);
      button.textContent = "Copied";
    } catch {
      button.textContent = "Select it to copy";
    }
    setTimeout(() => {
      button.textContent = "Copy";
    }, 1600);
  });

  // ------------------------------------------------------------ where the reader is

  const toc = $(".toc");
  if (toc && "IntersectionObserver" in window) {
    const links = new Map($$("a", toc).map((a) => [a.hash.slice(1), a]));
    const seen = new IntersectionObserver(
      (records) => {
        for (const r of records) {
          if (!r.isIntersecting) continue;
          for (const a of links.values()) a.classList.remove("active");
          links.get(r.target.id)?.classList.add("active");
        }
      },
      { rootMargin: "-15% 0px -75% 0px" },
    );
    for (const id of links.keys()) {
      const section = document.getElementById(id);
      if (section) seen.observe(section);
    }
  }
})();
