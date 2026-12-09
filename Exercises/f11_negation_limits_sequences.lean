import ProofsWithLean.Lib
setup_env

/-
# Sheet 11: Negation and limits of sequences

The 4 parts of Exercise 11.1 are special: there is nothing to prove!
You must instead complete the statement, writing only quantifiers
without negation and writing “tends to”.
On the other hand, you must use the rules of negation for composite
expressions (see Section 10.3 of the course).

Then check your answer by replacing the `sorry` in the proof
by `verifie`.

We recall the definition of “u tends to l”:
∀ ε > 0, ∃ N, ∀ n ≥ N, |u n - l| ≤ ε
-/

Exercise "11.1a Negation of « u tends to l »"
  Given: (u : ℕ → ℝ) (l : ℝ)
  Assume:
  Conclusion: (¬ u tends to l) ↔
    ∃ ε > 0, ∀ N, ∃ n ≥ N, |u n - l| > ε
Proof:
  verifie
QED

Exercise "11.1b Negation of « f is continuous at x₀ »"
  Given: (f : ℝ → ℝ) (x₀ : ℝ)
  Assume:
  Conclusion:
    ¬ (∀ ε > 0, ∃ δ > 0, ∀ x, |x - x₀| ≤ δ ⇒ |f x - f x₀| ≤ ε) ↔
    ∃ ε > 0, ∀ δ > 0, ∃ x, |x - x₀| ≤ δ ∧ |f x - f x₀| > ε
Proof:
  verifie
QED

/-
In the following exercise, it is useful to remember that
“∀ x x', ...” is an abbreviation for “∀ x, ∀ x', ...”.
Similarly, “∃ x x', ...” is an abbreviation for
“∃ x, ∃ x', ...”.
-/
Exercise "11.1c Negation of « f is uniformly continuous on ℝ »"
  Given: (f : ℝ → ℝ)
  Assume:
  Conclusion:
    ¬ (∀ ε > 0, ∃ δ > 0, ∀ x x', |x' - x| ≤ δ ⇒ |f x' - f x| ≤ ε) ↔
    ∃ ε > 0, ∀ δ > 0, ∃ x x', |x' - x| ≤ δ ∧ |f x' - f x| > ε
Proof:
  verifie
QED

Exercise "11.1d Negation of « f is sequentially continuous at x₀ »"
  Given: (f : ℝ → ℝ) (x₀ : ℝ)
  Assume:
  Conclusion:
    ¬ (∀ u : ℕ → ℝ, (u tends to x₀) ⇒ (f ∘ u) tends to (f x₀)) ↔
    ∃ u : ℕ → ℝ, (u tends to x₀) ∧ ¬ (f ∘ u) tends to (f x₀)
Proof:
  verifie
QED

/-
The rest of this sheet explores elementary applications of negation
in the study of convergence of real sequences.

We recall that “we conclude that” can reveal easy contradictions,
as in the following example.
-/

Example "Inequalities and contradiction"
  Given: (a b : ℝ)
  Assume: (h : a < b) (h' : b < a)
  Conclusion: False
Proof:
  Fact H : a < a by
    Calc
      a < b by hypothesis
      _ < a by hypothesis
  Since a < a we conclude that False
QED

/-
The following variant is also possible.
-/

Example "Inequalities and contradiction, a variant"
  Given: (a b : ℝ)
  Assume: (h : a < b) (h' : b < a)
  Conclusion: False
Proof:
  It suffices to prove that a < a
  Calc
    a < b by hypothesis
    _ < a by hypothesis
QED

/-
Warning: if you want to use this method with concrete numbers
rather than variables like `a` or `b`, you must help Lean
understand whether you are talking about real numbers or integers.

For example, if the goal is `False`, you can write
`It suffices to show that (2 : ℝ) ≤ 1`.

Or write

Fact contradictory : (2 : ℝ) ≤ 1 because
  …
Since 2 ≤ 1 we conclude that False

We recall that the database of implicitly usable lemmas contains,
among others, the lemmas:

`∀ x y, |x| ≤ y ↔ -y ≤ x ∧ x ≤ y`

`∀ p q r, r ≥ max p q ↔ r ≥ p ∧ r ≥ q`

`∀ p q, p ≤ max p q`

`∀ p q, q ≤ max p q`

We also have the definition, for any real sequence `u`:

`u tends to +∞` if `∀ A, ∃ N, ∀ n ≥ N, u n ≥ A`.
-/

Exercise "11.2 If u tends to +∞ then u does not tend to any finite limit"
  Given: (u : ℕ → ℝ)
  Assume:
  Conclusion: u tends to +∞ ⇒ ∀ l, ¬ u tends to l
Proof:
  Assume h: u tends to +∞
  Fix l : ℝ
  Let's prove that ¬ u tends to l
  Assume hc: u tends to l
  It suffices to prove that False
  Since u tends to +∞ we get N1 such that hN1 : ∀ n ≥ N1, u n ≥ l + 1
  Since u tends to l and 1/2 > 0 we get N2 such that hN2 : ∀ n ≥ N2, |u n - l| ≤ 1/2
  Since max N1 N2 ≥ N1 and ∀ n ≥ N1, u n ≥ l + 1 we get hN1' : u (max N1 N2) ≥ l + 1
  Since max N1 N2 ≥ N2 and ∀ n ≥ N2, |u n - l| ≤ 1/2 we get hN2' : |u (max N1 N2) - l| ≤ 1/2
  Since u (max N1 N2) ≥ l + 1 we get hdiff : u (max N1 N2) - l ≥ 1
  Since u (max N1 N2) - l ≥ 1 we get h1: u (max N1 N2) - l ≥ 0
  Since u (max N1 N2) - l ≥ 0 we get habsdiff: |u (max N1 N2) - l| = u (max N1 N2) - l
  Since |u (max N1 N2) - l| = u (max N1 N2) - l and u (max N1 N2) - l ≥ 1 we get hfinal' : |u (max N1 N2) - l| ≥ 1
  Since u (max N1 N2) - l ≥ 0 we get habs: |u (max N1 N2) - l| = u (max N1 N2) - l
  Since |u (max N1 N2) - l| = u (max N1 N2) - l and u (max N1 N2) - l ≤ 1/2 we get hfinal : |u (max N1 N2) - l| ≤ 1/2
  Since |u (max N1 N2) - l| ≤ 1/2 and 1/2 < 1 we get h3: |u (max N1 N2) - l| < 1
  Since |u (max N1 N2) - l| < 1 and |u (max N1 N2) - l| ≥ 1 we get h''': 1 < 1
  Since 1 < 1 we conclude that False
QED

Exercise "11.3 If u is non-decreasing and tends to l then all u n are less than l"
  Given: (u : ℕ → ℝ) (l : ℝ)
  Assume: (h : u tends to l) (h' : u is non-decreasing)
  Conclusion: ∀ n, u n ≤ l
Proof:
   We discuss depending on whether (∀ n, u n ≤ l) or ¬ (∀ n, u n ≤ l)
   Let's first prove that (∀ n, u n ≤ l) ⇒ (∀ n, u n ≤ l)
   Assume h'' : (∀ n, u n ≤ l)
   We conclude by hypothesis
   Let's now prove that ¬ (∀ n, u n ≤ l) ⇒ (∀ n, u n ≤ l)
   Assume h'' : ¬ (∀ n, u n ≤ l)
   It suffices to prove that False
   Since ¬ (∀ n, u n ≤ l) we get n0 such that hn0 : u n0 > l
   Since u tends to l and (u n0 - l)/2 > 0 we get N' such that hN' : ∀ n ≥ N', |u n - l| ≤ (u n0 - l)/2
   Since (∀ n ≥ N', |u n - l| ≤ (u n0 - l)/2) and N' ≥ N' we get hN'' : |u N' - l| ≤ (u n0 - l)/2
   We discuss depending on whether N' ≥ n0 or N' ≤ n0
   Assume hge : N' ≥ n0
   Since u is non-decreasing and N' ≥ n0 we get hun0 : u N' ≥ u n0
   Since u N' ≥ u n0 we get hdiff : u N' - l ≥ u n0 - l
   Since u N' - l ≥ u n0 - l and u n0 - l > 0 we get hfinal' : u N' - l > 0
   Since u n0 - l > 0 we get h1 : (u n0 - l) > (u n0 - l) / 2
   Since u N' - l ≥ u n0 - l and u n0 - l > (u n0 - l) / 2 we get hfinal'' : u N' - l > (u n0 - l) / 2
   Since u N' - l ≥ 0 we get habsdiff : |u N' - l| = u N' - l
   Since |u N' - l| = u N' - l and u N' - l > (u n0 - l) / 2 we get hfinal : |u N' - l| > (u n0 - l) / 2
   Since |u N' - l| > (u n0 - l) / 2 and |u N' - l| ≤ (u n0 - l) / 2 we get h3 : (u n0 - l) / 2 < (u n0 - l) / 2
   Since (u n0 - l) / 2 < (u n0 - l) / 2 we conclude that False
   Assume hle : N' ≤ n0
   Since (∀ n ≥ N', |u n - l| ≤ (u n0 - l)/2) and n0 ≥ N' we get hfinal : |u n0 - l| ≤ (u n0 - l)/2
   Since u n0 - l ≥ 0 we get habs : |u n0 - l| = u n0 - l
   Since |u n0 - l| ≤ (u n0 - l)/2 we get hfinal' : u n0 - l ≤ (u n0 - l)/2
   Since u n0 - l > 0 we get h1 : u n0 - l > (u n0 - l) / 2
   Since u n0 - l > (u n0 - l) / 2 and u n0 - l ≤ (u n0 - l)/2 we get h3 : (u n0 - l)/2 < (u n0 - l)/2
   Since (u n0 - l)/2 < (u n0 - l)/2 we conclude that False
QED

/-
In the following exercises, “A : Set ℝ” means that A is a set of
real numbers. We use the usual notation x ∈ A to say that a real
number x belongs to the set A.

The notation “∀ x ∈ A, ...” is an abbreviation for
“∀ x, x ∈ A ⇒ ...”.

Given a real number `x` and a set of real numbers `A`,
`x bounds from above A` means `∀ a ∈ A, a ≤ x`,
and
`x is the supremum of A` means
`x bounds from above A ∧ ∀ y, y bounds from above A ⇒ x ≤ y`.

Warning: the universal quantifier consumes everything to its right,
so parentheses are essential.
-/

Exercise "11.4 If x is the supremum of A, then for every y < x there exists
an element of A strictly greater than y"
  Given: (A : Set ℝ) (x : ℝ)
  Assume: (hx : x is the supremum of A)
  Conclusion: ∀ y, y < x ⇒ ∃ a ∈ A, y < a
Proof:
  Fix y₀ : ℝ
  Assume hlt : y₀ < x
  Let's prove that ∃ a ∈ A, y₀ < a
  It suffices to prove that ¬ (∀ a ∈ A, y₀ ≥ a)
  Assume h' : ∀ a ∈ A, y₀ ≥ a
  It suffices to prove that False
  Since ∀ a ∈ A, y₀ ≥ a we get hupper : y₀ bounds from above A
  Since (x bounds from above A ∧ ∀ y, y bounds from above A → x ≤ y) and
    y₀ bounds from above A we get hfinal' : x ≤ y₀
  Since y₀ < x and x ≤ y₀ we get hfinal : x < x
  Since x < x we conclude that False
QED

/-
The following exercise is a variant of Exercise 10.9.
The command Exercise-lemma ensures that this statement can be used
implicitly by the commands `Since` or `It suffices to show that`.
-/
Exercise-lemma inferior_if_inferior_plus_eps
  "Let x and y be real numbers. If y ≤ x + ε for all ε positive, then y ≤ x."
  Given: (x y : ℝ)
  Assume:
  Conclusion: (∀ ε > 0, y ≤ x + ε) ⇒ y ≤ x
Proof:
  Let's prove the contrapositive: ¬ (y ≤ x) ⇒ ¬ (∀ ε > 0, y ≤ x + ε)
  Assume h : ¬ (y ≤ x)
  Since ¬ (y ≤ x) we get h' : y > x
  It suffices to prove that ∃ ε > 0, y > x + ε
  Let's prove that (y - x)/2 works
  Let's first prove that (y - x)/2 > 0
  Since y - x > 0 we conclude that (y - x)/2 > 0
  Let's now prove that y > x + (y - x)/2
  Since y - x > 0 we get h'' : y - x > (y - x)/2
  Since y - x > (y - x)/2 we get h''' : y > x + (y - x)/2
  We conclude by hypothesis
QED


Exercise "11.6 If u tends to x and u n ≤ y for all n, then x ≤ y"
  Given: {x y : ℝ} {u : ℕ → ℝ}
  Assume: (hu : u tends to x) (ineg : ∀ n, u n ≤ y)
  Conclusion: x ≤ y
Proof:
  We discuss depending on whether x ≤ y or ¬ (x ≤ y)
  Let's first prove that x ≤ y ⇒ x ≤ y
  Assume h : x ≤ y
  We conclude by hypothesis
  Let's now prove that ¬ (x ≤ y) ⇒ x ≤ y
  Assume h : ¬ (x ≤ y)
  It suffices to prove that False
  Since ¬ (x ≤ y) we get h' : x > y
  Since x > y we get h'' : (x - y)/2 > 0
  Since u tends to x and (x - y)/2 > 0 we get N such that hN : ∀ n ≥ N, |u n - x| ≤ (x - y)/2
  Since ∀ n, u n ≤ y we get ineqN : u N ≤ y
  Since (∀ n ≥ N, |u n - x| ≤ (x - y)/2) and N ≥ N we get hN' : |u N - x| ≤ (x - y)/2
  Since |u N - x| ≤ (x - y)/2 we get hdiff : u N - x ≥  - ((x - y)/2)
  Since u N - x ≥ - ((x - y)/2) we get hfinal' : u N ≥ x - ((x - y)/2)
  Since x - ((x - y)/2) > y and u N ≥ x - ((x - y)/2) we get hfinal : u N > y
  Since u N > y and u N ≤ y we get h3 : y < y
  Since y < y we conclude that False
QED
