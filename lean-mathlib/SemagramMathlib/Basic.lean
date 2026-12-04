module

public import Mathlib.Data.Nat.Prime.Basic

/-! A first file, so the package builds against Mathlib before any result lives here. -/

public section

namespace SemagramMathlib

/-- Two is prime: the smallest check that Mathlib is imported and its cache is in use. -/
theorem two_prime : Nat.Prime 2 := Nat.prime_two

end SemagramMathlib

end
