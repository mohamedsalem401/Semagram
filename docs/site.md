# The site

*How the public site is built and why it looks the way it does. `python -m semagram site` builds
it from the semagrams; the code is in `semagram/website.py`, `semagram/figure.py`,
`semagram/typeset.py` and `semagram/leanscan.py`. It is live at
<https://mohamedsalem401.github.io/Semagram/>.*

## What it is for

Each semagram becomes a page that reads like a short paper: a summary, the key idea, a figure,
the argument in steps, and then the evidence (the Lean statement, the checks and the sources).
A reader who knows no Lean should understand the result from the top half. A reader who wants
to check it should find everything they need in the bottom half.

Three rules decide most questions:

1. **Reads like a paper.** It has a serif text column about 68 characters wide, a theorem box,
   a numbered argument, figures with captions and a reference list. Chrome stays quiet.
2. **Honest at a glance.** Every page shows its status where the title is: *Checked by Lean*
   only for `proved` and `explained`. The sources name any other proof of it, as the `.sgm` does.
3. **Static and self-contained.** It is plain HTML and CSS, with a small script that only adds
   things (search, highlighting, copy buttons). It makes no requests to other sites: no web
   fonts, no CDN, no analytics. So it works offline, from any static host, and under any path.

## Pages

| Path | Page | Made from |
|---|---|---|
| `/` | Home: what Semagram is, open problems in numbers, the three newest news items, the latest results, how to read a page | every semagram, `loop/news.json` |
| `/proofs/` | The library: results ranked, then methods, tools and theories, with tags, filters, a search and a choice of order | every semagram |
| `/problems/` | Open problems in numbers, how they are counted, and each problem with its source and who settled it first: here, or someone earlier by the same argument or by another route | `problem` lines |
| `/news/` | What the loop has done, newest first, each item with its tier and a link to its output: an entry's page, or the file in the repository for what the site does not publish (the atlas, research) | `loop/news.json` |
| `/proofs/<id>/` | One entry, as an article | `semagrams/<id>.sgm` |
| `/fields/` | The fields, with their counts | `fields:` |
| `/fields/<field>/` | One field's entries | `fields:` |
| `/about/` | How the pages are made and checked, and how to check them yourself | `semagram/website_assets/about.html` |
| `/feed.xml` | Atom feed of entries and news items, newest first | git dates, `loop/news.json` |
| `/sitemap.xml`, `/robots.txt` | for search engines | every page |
| `/llms.txt` | every entry with its summary and a link to its `.sgm` text | every semagram |
| `/404.html` | not found | — |

Every link inside the site is relative, so the same files work under `/`, under
`/Semagram/` on GitHub Pages, and from disk. Only the canonical URL, the sitemap and the feed
use the absolute `--base-url`.

## An entry's page

From top to bottom:

1. **Breadcrumb** (Library › its first field) and a **kicker**: its level (Result, Method,
   Tool, Theory) and fields.
2. **Title** and **summary** (`summary:`, else the claim), then the **tags** (below). A meta
   line gives the status seal, the rank, the reading time and the dates from git (first added,
   last changed).
3. **The statement** in a theorem box, labelled by level: Theorem, Method, Tool or Framework.
   An entry that is only `tested` is labelled Conjecture. Under it, **Open problems**: each
   `problem` line, with what the proof does to it, what its source says, and citations into
   the reference list.
4. **Key idea** (`insight:`): the one move that makes it work, in a sentence or two.
5. **Figure 1**: the semagram's graph, drawn as SVG at build time (`figure.py`). Nodes are
   boxes, labelled by kind and coloured by kind. Edges carry their relation word. Under it,
   *Read the figure* lists every node and edge in full, for small screens and screen readers.
6. **The argument**: the steps, numbered. Each step lists the parts of the figure it uses;
   hovering a step lights them up in the figure.
7. **Related**: the `match` lines, as links with their reasons.
8. **Checked by Lean**: the pinned statement, the proofs and the lemmas (each linked to its
   line on GitHub), the checks that tie the definitions to the words, and the commands to
   check it yourself.
9. **Sources and credit**: `source:` and the `ref` lines, with OEIS numbers, arXiv ids and
   URLs linked.
10. **Downloads and citation**: the `.sgm` text, a `.lean` file that re-checks the claim,
    the Lean modules it lives in, and a BibTeX entry.

On wide screens a contents list sits in the left margin and follows the reader.

## Content the format adds

Three optional parts of the `.sgm` format feed the page
([semagram-format.md](semagram-format.md)):

- `summary:` is the abstract: what it says and why it is interesting, in two or three
  sentences for a reader with no Lean.
- `insight:` is the key idea: the one move that makes the proof work.
- `ref <key> : <citation>` adds one reference. A URL in the citation becomes its link.

Pages without them still build. The summary falls back to the claim, and the key idea is left
out.

## Ranking, tags and open problems

The library ranks its results (`level: fact`) by `rank_key`: importance first, then checked
before not, then the open problems an entry settles and takes on, then the size of its proof.
Methods, tools and theories are listed after the results in the same order, without numbers.

| Tag | From | Shown as |
|---|---|---|
| open problem | `problem` lines | *Open problem proved*, *3 open problems proved*, *disproved*, *reduced* |
| importance | `importance:` | *Notable*, *Minor*, *Classical*; *Landmark* and *Major* are kept for really big results |
| proof size | `leanscan.size`: the lines of Lean the proof takes, with every lemma and definition in the library it rests on | *Short* (under 50 lines), *Medium* (under 200), *Long* (under 1000), *Very long* |
| thinking | `tags:` | *Visual*, *Algebraic*, … |

Every tag links to the library filtered to it (`/proofs/?tag=notable`). The library's filter
picks any value within a facet and all facets together, and keeps its state in the URL.

The numbers on the home page, the library and `/problems/` are counted from the `problem` lines.
Only an entry Lean has checked may carry one, so a problem counts as solved only when a checked
proof settles it. A problem counts as closed only when its own source says so, and the date it
was read is shown. When someone settled a problem before this proof, the page says who, and
whether by the same argument or by another route; a problem no one settled before is counted
as *solved here first*, on the home page and on `/problems/`.

## Typesetting the prose

The `.sgm` prose is plain text, such as `n(5n - 3)/2`. `typeset.py` turns it into HTML in one
escaped pass:

- a lone letter is a variable, in italics (`n`, `F(n)`, `2n`). The words *a*, *A* and *I*
  stay roman unless a bracket follows, as in `a(n)`;
- `^2` and `^(n + 1)` become superscripts. `-` between terms becomes a minus sign. `*`
  becomes `·`, and `>=`, `<=` and `!=` become `≥`, `≤` and `≠`. `+ ... +` becomes `+ ⋯ +`;
- `` `code` `` stays as code;
- OEIS A-numbers, arXiv ids and URLs become links.

It never runs on Lean text. Statements and checks are shown as written, in monospace.

## Look

| Token | Value | Why |
|---|---|---|
| Body | Charter, Sitka Text, Cambria, Georgia, serif; 19px; line height 1.65 | reads like a paper, with no web font to load |
| Interface | system-ui | labels, navigation and badges stay out of the way |
| Code | ui-monospace, Cascadia Code, Menlo, Consolas | Lean |
| Measure | 68ch for text; figures may be wider, up to 60rem | long lines tire the eye; diagrams need room |
| Paper | `#fbfaf7` on light, `#16171a` on dark | warm paper, not screen white |
| Ink | `#1f2328` / `#e6e3dc` | — |
| Accent | `#2b4c9b` / `#8fb0ff` | links and the current place |
| Checked | `#1d7048` / `#6fd3a0` | the Lean seal |
| Tested | `#94620c` / `#e7b45a` | numbers agree, no proof yet |

Node kinds each have a colour that keeps their meaning across pages: object, picture, claim,
tool, operation, quantity, example and question. Dark mode follows the system. Print hides the
navigation and keeps the article.

## Being found

- Each page has its own title and description, a canonical URL and Open Graph tags.
- Entries carry JSON-LD (`ScholarlyArticle`, with `BreadcrumbList`), with their abstract,
  fields, dates, licence and citations.
- `sitemap.xml`, `robots.txt`, the Atom feed and `llms.txt`.
- Clean URLs (`/proofs/gauss-sum/`) that never change while the id does not change.

## Publishing

`.github/workflows/pages.yml` builds the site on every push to `main` and deploys it to GitHub
Pages. It checks out the whole history, since the dates come from git, and takes the base URL
from GitHub's Pages settings, so the canonical links, the sitemap and the feed follow the
address the site is served from.

So the site keeps itself current: a news item added to `loop/news.json` and pushed is on `/news/`,
the home page and the feed a few minutes later, with no step of its own.

To move it to a domain of your own:

1. Point the domain at GitHub Pages with your DNS provider: four `A` records for the apex
   (185.199.108.153, 185.199.109.153, 185.199.110.153 and 185.199.111.153), or a `CNAME`
   record from `www` to `mohamedsalem401.github.io`.
2. Set it as the custom domain under the repository's Settings, Pages, and tick *Enforce HTTPS*
   once the certificate is ready.
3. Run the workflow again. The base URL, and with it every absolute link, moves to the domain.

## Checks

`python -m semagram site --check` builds into a temporary folder and fails when a page has a
broken internal link or an asset is missing. CI runs it. `tests/test_website.py`,
`tests/test_figure.py`, `tests/test_typeset.py` and `tests/test_leanscan.py` test the parts.
