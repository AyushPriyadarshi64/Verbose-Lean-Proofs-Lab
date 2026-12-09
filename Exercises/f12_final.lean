import ProofsWithLean.LibBis
import ProofsWithLean.Lib
-- import Exercises.f08_subsequences
setup_env


open m154
/-
# Sheet 12: The grand finale
-/

/-
This sheet uses the entire MDD 154 course to prove several of the most
subtle theorems of the first-semester analysis course: the sequential
characterization of upper bounds, the equivalence between sequential
continuity and continuity, the fact that every function continuous on
a closed interval is bounded and attains its maximum, and finally the
Intermediate Value Theorem.

It is pointless to attempt this sheet without being comfortable with
the previous ones. Reviewing earlier sheets and asking questions is
always a good idea.

We begin with a preliminary warm-up: a variant of passing to the limit
in an inequality proved in Sheet 11, with the opposite inequality and
only from some rank onward. This result will be used in the proof of
the Intermediate Value Theorem (recall that any statement introduced
with the keyword `Exercise-lemma` becomes a lemma that can be used
implicitly in subsequent exercises).

We may use the usual lemmas:

  `∀ x y, |x| ≤ y ⇔ -y ≤ x ∧ x ≤ y`

  `∀ p q r, r ≥ max p q ⇔ r ≥ p ∧ r ≥ q`

  `∀ p q, p ≤ max p q`

  `∀ p q, q ≤ max p q`

as well as the lemma

  `∀ x y, (∀ ε > 0, y ≤ x + ε) ⇒ y ≤ x`

proved in Sheet 11.
-/

Exercise-lemma le_lim
  "12.01 If u tends to x and y ≤ u n for all sufficiently large n, then y ≤ x."
  Given: {x y : ℝ} {u : ℕ → ℝ}
  Assume: (hu : u tends to x)
          (ineg : ∃ N, ∀ n ≥ N, y ≤ u n)
  Conclusion: y ≤ x
Proof:
  Assume for contradiction H : y > x
  Since u tends to x we get h1: ∀ ε > 0, ∃ N₁, ∀ n ≥ N₁, |u n - x| ≤ ε
  Set ε := (y - x)/2
  Since y > x we get h2: (y-x)/2 > 0
  Since (y-x)/2 > 0 we get h3: ε > 0
  Since ∀ ε > 0, ∃ N₁, ∀ n ≥ N₁, |u n - x| ≤ ε and ε > 0 we get N₁
    such that h4 : ∀ n ≥ N₁, |u n - x| ≤ (y - x)/2
  Since ∃ N, ∀ n ≥ N, y ≤ u n we get N₂
    such that h5 : ∀ n ≥ N₂, y ≤ u n
  Set N := max N₁ N₂
  Since ∀ n ≥ N₁, |u n - x| ≤ (y - x)/2 and N ≥ N₁ we get h6 : |u N - x| ≤ (y - x)/2
  Since |u N - x| ≤ (y - x)/2 we get h7 : u N - x ≤ (y - x)/2
  Since u N - x ≤ (y - x)/2 we get h8 : u N ≤ (x + y)/2
  Since ∀ n ≥ N₂, y ≤ u n and N ≥ N₂ we get h9 : y ≤ u N
  Since u N ≤ (x + y)/2 and y ≤ u N we get h10 : y ≤ (x + y)/2
  Since y ≤ (x + y)/2 we get h11 : y ≤ x
  Since y ≤ x and y > x we get h12 : y < y
  Since y < y we conclude that False
QED

/-
The first serious objective of this sheet is to prove the sequential
characterization of upper bounds. For this, and for what follows, we
will need many results from the previous sheets, and a few extras.

In Sheet 8, we proved that a constant sequence converges to its value:

  `∀ (x : ℝ), (sequence n ↦ x) tends to x`

In Sheet 11, we introduced the following definitions:

A real number x is an upper bound of a set of real numbers A:
  `x bounds from above A` means `∀ a ∈ A, a ≤ x`

A real number x is the supremum of a set of real numbers A:
  `x is the supremum of A` means
  `x bounds from above A ∧ ∀ y, y bounds from above A ⇒ x ≤ y`
and showed that if x is the supremum of A, then for every y < x,
there exists an element of A strictly greater than y:

  `x is the supremum of A ⇒ (∀ y < x, ∃ a ∈ A, y < a)`

We also showed:
  `(u tends to x) ∧ (∀ n, u n ≤ y) ⇒ x ≤ y`

In the following exercises, one may also use the lemmas:

  `∀ n : ℕ, 1/(n + 1) > 0`

  `∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, 1/(n + 1 : ℝ) ≤ ε`

and the following easy consequences:

  `limit_if_bounded_by_inv (h : ∀ n, |u n - x| ≤ 1/(n+1)) : u tends to x`

  `∀ x : ℝ, (sequence n ↦ x + 1/(n+1)) tends to x`

  `∀ x : ℝ, (sequence n ↦ x - 1/(n+1)) tends to x`

Be careful with statements such as `∀ n : ℕ, 1/(n + 1) > 0`.
Without `: ℕ`, Lean cannot know whether the quantification is over
natural numbers or real numbers.

We will use the squeeze theorem proved earlier:

  `∀ u v w,
     (lim_u : u tends to l) ∧ (lim_w : w tends to l) ∧
     (hu : ∀ n, u n ≤ v n) ∧ (hw : ∀ n, v n ≤ w n)
     ⇒ v tends to l`

To apply it, we will write:

  By the squeeze theorem it suffices to show that
    u tends to l and
    w tends to l and
    ∀ n, u n ≤ v n and
    ∀ n, v n ≤ w n

Finally, note the appearance below of the command
`As ... we choose ... such that`, corresponding to the axiom of choice.
-/

Exercise-lemma upper_bound_to_sequence
  "12.02a If x is the supremum of a set A, then there exists a sequence of
   elements of A that tends to x."
  Given: {A : Set ℝ} {x : ℝ}
  Assume: (h : x is the supremum of A)
  Conclusion: ∃ u : ℕ → ℝ, (u tends to x) ∧ ∀ n, u n ∈ A
Proof:
  Fact F1 : ∀ n : ℕ, ∃ a ∈ A, x - 1/(n+1) < a by
    Since x is the supremum of A we get h1 : ∀ y < x, ∃ a ∈ A, y < a
    Fix n : ℕ
    Since 1/(n + 1) > 0 we get h2 : x - 1/(n+1) < x
    Since x - 1/(n+1) < x and ∀ y < x, ∃ a ∈ A, y < a we conclude that ∃ a ∈ A, x - 1/(n+1) < a
  Since ∀ n : ℕ, ∃ a ∈ A, x - 1/(n+1) < a
    we choose u such that
      hu : ∀ n, u n ∈ A
      and hu' : ∀ n : ℕ, x - 1/(n+1) < u n
  Let's prove that ∃ u, (u tends to x) ∧ ∀ (n : ℕ), u n ∈ A
  Let's prove that u works
  Let's first prove that ∀ (n : ℕ), u n ∈ A
  We conclude by hypothesis
  Let's now prove that u tends to x
  Fix ε > 0
  Since x is the supremum of A we get h2 : x bounds from above A
  Since x bounds from above A and ∀ n: ℕ, u n ∈ A we get h3 : ∀ n: ℕ, u n ≤ x
  Fact F2 : ∀ n : ℕ, u n < x + 1/(n+1) by
    Fix n : ℕ
    Since 1/(n + 1) > 0 we get h4 : x < x + 1/(n+1)
    Since u n ≤ x and x < x + 1/(n+1) we get h5 : u n < x + 1/(n+1)
    We conclude by hypothesis
  Fact F3 : ∀ n : ℕ, |u n - x| ≤ 1/(n+1) by
    Fix n : ℕ
    Fact case1 : u n - x ≤ 1/(n+1) by
      Since u n < x + 1/(n+1) we get h6 : u n - x < 1/(n+1)
      Since u n - x < 1/(n+1) we get h7 : u n - x ≤ 1/(n+1)
      We conclude by hypothesis
    Fact case2 : -(1/(n+1)) ≤ u n - x by
      Calc
        -(1/(n+1)) = -x + (x - 1/(n+1)) by computation
        _ < -x + u n since x - 1/(n+1) < u n
        _ ≤ u n - x by computation
    Since u n - x ≤ 1/(n+1) and -(1/(n+1)) ≤ u n - x we get h8 : |u n - x| ≤ 1/(n+1)
    We conclude by hypothesis
  By limite_inv_succ applied to ε using that ε > 0 we get N such that
    hN : ∀ n ≥ N, 1/(n + 1 : ℝ) ≤ ε
  Let's prove that N works
  Fix n ≥ N
  Since ∀ n : ℕ, |u n - x| ≤ 1/(n+1) we get h9 : |u n - x| ≤ 1/(n+1)
  Since ∀ n ≥ N, 1/(n + 1 : ℝ) ≤ ε and n ≥ N we get h10 : 1/(n + 1 : ℝ) ≤ ε
  Since |u n - x| ≤ 1/(n+1) and 1/(n + 1 : ℝ) ≤ ε we conclude that |u n - x| ≤ ε
QED

/-
We now prove the converse, which is much easier.
To simplify the administrative part, instead of assuming the existence
of a sequence, we include it directly in the statement.
-/

Exercise-lemma supremum_if_upper_bound_and_sequence
  "12.02b If x is an upper bound of A and there exists a sequence of elements
   of A tending to x, then x is the supremum of A."
  Given: {A : Set ℝ} {x : ℝ} {u : ℕ → ℝ}
  Assume: (x_maj : x bounds from above A)
          (u_x : u tends to x)
          (u_A : ∀ n, u n ∈ A)
  Conclusion: x is the supremum of A
Proof:
  It suffices to prove that x bounds from above A ∧ ∀ y, y bounds from above A ⇒ x ≤ y
  Let's first prove that x bounds from above A
  We conclude by hypothesis
  Let's now prove that ∀ y, y bounds from above A ⇒ x ≤ y
  Fix y : ℝ
  Assume y_maj : y bounds from above A
  Since ∀ n, u n ∈ A and y bounds from above A we get h1 : ∀ n, u n ≤ y
  Since (u tends to x) and ∀ n, u n ≤ y we get h2 : x ≤ y
  We conclude by hypothesis
QED

/-
The following exercises use the definition of continuity of a function
from ℝ to ℝ at a point.

`f is continuous at x₀` means
`∀ ε > 0, ∃ δ > 0, ∀ x, |x - x₀| ≤ δ ⇒ |f x - f x₀| ≤ ε`
-/

Exercise-lemma seq_continuous_if_continuous
  "12.03 A function continuous at x₀ is sequentially continuous at x₀"
  Given: {f : ℝ → ℝ} {u : ℕ → ℝ}
  Assume: (hf : f is continuous at x₀) (hu : u tends to x₀)
  Conclusion: f ∘ u tends to f x₀
Proof:
  Since f is continuous at x₀ we get h1 : ∀ ε > 0, ∃ δ > 0, ∀ x, |x - x₀| ≤ δ ⇒ |f x - f x₀| ≤ ε
  Since u tends to x₀ we get h2 : ∀ δ > 0, ∃ N, ∀ n ≥ N, |u n - x₀| ≤ δ
  Fix ε > 0
  Since ∀ ε > 0, ∃ δ > 0, ∀ x, |x - x₀| ≤ δ ⇒ |f x - f x₀| ≤ ε and ε > 0
    we get δ₀ such that
      h3 : δ₀ > 0
      and h4 : ∀ x, |x - x₀| ≤ δ₀ ⇒ |f x - f x₀| ≤ ε
  Since ∀ δ > 0, ∃ N, ∀ n ≥ N, |u n - x₀| ≤ δ and δ₀ > 0
    we get N₀ such that
      h5 : ∀ n ≥ N₀, |u n - x₀| ≤ δ₀
  Let's prove that ∃ N, ∀ n ≥ N, |f (u n) - f x₀| ≤ ε
  Let's prove that N₀ works
  Fix n ≥ N₀
  Since ∀ n ≥ N₀, |u n - x₀| ≤ δ₀ and n ≥ N₀ we get h6 : |u n - x₀| ≤ δ₀
  Since |u n - x₀| ≤ δ₀ and ∀ x, |x - x₀| ≤ δ₀ ⇒ |f x - f x₀| ≤ ε we get h7 : |f (u n) - f x₀| ≤ ε
  We conclude by hypothesis
QED

Exercise "12.04 Sequential continuity at x₀ implies continuity at x₀."
  Given: (f : ℝ → ℝ) (x₀ : ℝ)
  Assume:
  Conclusion:
    (∀ u : ℕ → ℝ, (u tends to x₀) ⇒ f ∘ u tends to f x₀) ⇒
    f is continuous at x₀
Proof:
  Assume hseq : ∀ u : ℕ → ℝ, (u tends to x₀) ⇒ f ∘ u tends to f x₀
  Assume for contradiction H : ¬ (f is continuous at x₀)
  Since ¬ (f is continuous at x₀) we get hpos: ¬ (∀ ε > 0, ∃ δ > 0, ∀ x, |x - x₀| ≤ δ ⇒ |f x - f x₀| ≤ ε)
  Since ¬ (∀ ε > 0, ∃ δ > 0, ∀ x, |x - x₀| ≤ δ ⇒ |f x - f x₀| ≤ ε) we get hexists: ∃ ε > 0, ∀ δ > 0, ∃ x, |x - x₀| ≤ δ ∧ |f x - f x₀| > ε
  Since ∃ ε > 0, ∀ δ > 0, ∃ x, |x - x₀| ≤ δ ∧ |f x - f x₀| > ε
    we get ε₀ such that
      hεpos : ε₀ > 0
      and hδ : ∀ δ > 0, ∃ x, |x - x₀| ≤ δ ∧ |f x - f x₀| > ε₀
  Fact F1 : ∀ n : ℕ, ∃ x, |x - x₀| ≤ 1/(n+1) ∧ |f x - f x₀| > ε₀ by
    Fix n : ℕ
    Since ∀ δ > 0, ∃ x, |x - x₀| ≤ δ ∧ |f x - f x₀| > ε₀ and 1/(n+1) > 0 we get h1 : ∃ x, |x - x₀| ≤ 1/(n+1) ∧ |f x - f x₀| > ε₀
    We conclude by hypothesis
  Since ∀ n : ℕ, ∃ x, |x - x₀| ≤ 1/(n+1) ∧ |f x - f x₀| > ε₀
    we choose u such that
      hu : ∀ n, |u n - x₀| ≤ 1/(n+1) ∧ |f (u n) - f x₀| > ε₀
  Fact F2 : u tends to x₀ by
    By limite_si_inferieur_un_sur it suffices to prove that ∀ n : ℕ, |u n - x₀| ≤ 1/(n+1)
    Fix n : ℕ
    Since ∀ n, |u n - x₀| ≤ 1/(n+1) ∧ |f (u n) - f x₀| > ε₀ we get h1 : |u n - x₀| ≤ 1/(n+1)
    We conclude by hypothesis
  Fact F3 : ∀ n, |f (u n) - f x₀| > ε₀ by
    Fix n : ℕ
    Since ∀ n, |u n - x₀| ≤ 1/(n+1) ∧ |f (u n) - f x₀| > ε₀ we get h2 : |f (u n) - f x₀| > ε₀
    We conclude by hypothesis
  We discuss depending on whether f ∘ u tends to f x₀ or ¬ (f ∘ u tends to f x₀)
  Assume hlim : f ∘ u tends to f x₀
  Since f ∘ u tends to f x₀ and ε₀ > 0 we get N such that hN : ∀ n ≥ N, |f (u n) - f x₀| ≤ ε₀
  Since ∀ n, |f (u n) - f x₀| > ε₀ we get hcontr : |f (u N) - f x₀| > ε₀
  Since ∀ n ≥ N, |f (u n) - f x₀| ≤ ε₀ and N ≥ N we get hε : |f (u N) - f x₀| ≤ ε₀
  Since |f (u N) - f x₀| > ε₀ and |f (u N) - f x₀| ≤ ε₀ we get hcontr2 : ε₀ < ε₀
  Since ε₀ < ε₀ we conclude that False
  Assume hnotlim : ¬ (f ∘ u tends to f x₀)
  Since ∀ u : ℕ → ℝ, (u tends to x₀) ⇒ f ∘ u tends to f x₀ and u tends to x₀ we get hlim2 : f ∘ u tends to f x₀
  Since f ∘ u tends to f x₀ and ¬ (f ∘ u tends to f x₀) we get hcontr3 : False
  Since False we conclude that False
QED

/-
We now use the usual notation [a, b] for a closed interval.
Recall:
  `x ∈ [a, b] ⇔ a ≤ x ∧ x ≤ b`
-/

Exercise-lemma extracted_infinite_limit
  "12.5 If u tends to +∞ then all extracted sequences also tend to +∞."
  Given: {u : ℕ → ℝ}
  Assume: (h : u tends to +∞) (hφ : φ is an extraction)
  Conclusion: u ∘ φ tends to +∞
Proof:
  It suffices to prove that ∀ M, ∃ N, ∀ n ≥ N, M ≤ u (φ n)
  Fix M : ℝ
  Since u tends to +∞ we get h1 : ∃ N, ∀ n ≥ N, M ≤ u n
  Since ∃ N, ∀ n ≥ N, M ≤ u n we get N₀ such that hN₀ : ∀ n ≥ N₀, M ≤ u n
  Let's prove that N₀ works
  Fix n ≥ N₀
  Since φ is an extraction we get h2 : φ n ≥ n
  Since φ n ≥ n and n ≥ N₀ we get h3 : φ n ≥ N₀
  Since ∀ n ≥ N₀, M ≤ u n and φ n ≥ N₀ we get h4 : M ≤ u (φ n)
  We conclude by hypothesis
QED

Exercise-lemma infinite_squeeze
  "12.06 The squeeze theorem for infinite limits."
  Given: {u v : ℕ → ℝ}
  Assume: (hu : u tends to +∞) (huv : ∀ n, u n ≤ v n)
  Conclusion: v tends to +∞
Proof:
  It suffices to prove that ∀ M, ∃ N, ∀ n ≥ N, M ≤ v n
  Fix M : ℝ
  Since u tends to +∞ we get h1 : ∃ N, ∀ n ≥ N, M ≤ u n
  Since ∃ N, ∀ n ≥ N, M ≤ u n we get N₀ such that hN₀ : ∀ n ≥ N₀, M ≤ u n
  Let's prove that N₀ works
  Fix n ≥ N₀
  Since ∀ n, u n ≤ v n we get h2 : u n ≤ v n
  Since ∀ n ≥ N₀, M ≤ u n and n ≥ N₀ we get h3 : M ≤ u n
  Since M ≤ u n and u n ≤ v n we get h4 : M ≤ v n
  We conclude by hypothesis
QED

Exercise-lemma bounded_segment
  "12.07 Every function continuous on a closed interval is bounded above."
  Given: {f : ℝ → ℝ} {a b : ℝ}
  Assume: (hf : ∀ x ∈ [a, b], f is continuous at x)
  Conclusion: ∃ M, ∀ x ∈ [a, b], f x ≤ M
Proof:
  Assume for contradiction H : ∀ M, ∃ x ∈ [a, b], M < f x
  Fact F : ∀ n : ℕ, ∃ x ∈ [a, b], f x > n by
    Fix n
    We conclude by hypothesis
  Since ∀ n : ℕ, ∃ x ∈ [a, b], f x > n
    we choose u : ℕ → ℝ
      such that hu : ∀ n, u n ∈ [a, b]
      and hu' : ∀ n, f (u n) > n
  By bolzano_weierstrass using that ∀ n : ℕ, u n ∈ [a, b]
    we get
      (c : ℝ) (c_mem : c ∈ [a, b])
      (φ : ℕ → ℕ) (φ_extr : φ is an extraction)
      (lim_uφ : u ∘ φ tends to c)
  Since ∀ x ∈ [a, b], f is continuous at x and c ∈ [a, b] we get h1 : f is continuous at c
  Since f is continuous at c and u ∘ φ tends to c we get h2 : f ∘ (u ∘ φ) tends to f c
  Since f ∘ (u ∘ φ) tends to f c we get h3 : ∀ ε > 0, ∃ N, ∀ n ≥ N, |f (u (φ n)) - f c| ≤ ε
  Since ∀ ε > 0, ∃ N, ∀ n ≥ N, |f (u (φ n)) - f c| ≤ ε and 1 > 0 we get N₀ such that h4 : ∀ n ≥ N₀, |f (u (φ n)) - f c| ≤ 1
  By limite_suite_id applied to f c + 1 we get N₁ such that
    h5 : ∀ n ≥ N₁, (n : ℝ) ≥ f c + 1
  Set n₀ := max N₀ N₁
  Since ∀ n ≥ N₀, |f (u (φ n)) - f c| ≤ 1 and n₀ ≥ N₀ we get h6 : |f (u (φ n₀)) - f c| ≤ 1
  Since |f (u (φ n₀)) - f c| ≤ 1 we get h7' : f (u (φ n₀)) - f c ≤ 1
  Since f (u (φ n₀)) - f c ≤ 1 we get h7 : f (u (φ n₀)) ≤ f c + 1
  Since ∀ n ≥ N₁, (n : ℝ) ≥ f c + 1 and n₀ ≥ N₁ we get h8 : (n₀ : ℝ) ≥ f c + 1
  Since φ is an extraction we get h9 : φ n₀ ≥ n₀
  Since φ n₀ ≥ n₀ we get h10 : (φ n₀ : ℝ) ≥ n₀
  Since ∀ n, f (u n) > n we get h11 : f (u (φ n₀)) > φ n₀
  Since f (u (φ n₀)) > φ n₀ and (φ n₀ : ℝ) ≥ n₀ we get h12 : f (u (φ n₀)) > n₀
  Since f (u (φ n₀)) > n₀ and (n₀ : ℝ) ≥ f c + 1 we get h13 : f (u (φ n₀)) > f c + 1
  Since f (u (φ n₀)) > f c + 1 and f (u (φ n₀)) ≤ f c + 1 we get h14 : f c + 1 < f c + 1
  Since f c + 1 < f c + 1 we conclude that False
QED

Exercise-lemma continuous_opposite
  "12.08 If f is continuous at x₀, then -f is also continuous at x₀."
  Given: {f : ℝ → ℝ} {x₀ : ℝ}
  Assume: (h : f is continuous at x₀)
  Conclusion: (fun x ↦ -f x) is continuous at x₀
Proof:
  Since f is continuous at x₀ we get hcont : ∀ ε > 0, ∃ δ > 0, ∀ x, |x - x₀| ≤ δ ⇒ |f x - f x₀| ≤ ε
  Fix ε > 0
  Since ∀ ε > 0, ∃ δ > 0, ∀ x, |x - x₀| ≤ δ ⇒ |f x - f x₀| ≤ ε and ε > 0
    we get δ₀ such that
      hδ : δ₀ > 0
      and hε : ∀ x, |x - x₀| ≤ δ₀ ⇒ |f x - f x₀| ≤ ε
  Let's prove that ∃ δ > 0, ∀ x, |x - x₀| ≤ δ ⇒ |-f x - (-f x₀)| ≤ ε
  Let's prove that δ₀ works
  It suffices to prove that (δ₀ > 0 ∧ ∀ (x : ℝ), |x - x₀| ≤ δ₀ ⇒ |-f x - -f x₀| ≤ ε)
  Let's first prove that δ₀ > 0
  We conclude by hypothesis
  Let's now prove that ∀ x, |x - x₀| ≤ δ₀ ⇒ |-f x - (-f x₀)| ≤ ε
  Fix x : ℝ
  Assume hδ₀ : |x - x₀| ≤ δ₀
  Since ∀ x, |x - x₀| ≤ δ₀ ⇒ |f x - f x₀| ≤ ε and |x - x₀| ≤ δ₀ we get h1 : |f x - f x₀| ≤ ε
  Calc
    |-f x - (-f x₀)| = |(-f x₀) - (-f x)| by computation
    _ = |f x - f x₀| by computation
    _ ≤ ε since |f x - f x₀| ≤ ε
QED

Exercise-lemma bounded_below_segment
  "12.09 Every function continuous on a closed interval is bounded below."
  Given: {f : ℝ → ℝ} {a b : ℝ}
  Assume: (hf : ∀ x ∈ [a, b], f is continuous at x)
  Conclusion: ∃ m, ∀ x ∈ [a, b], m ≤ f x
Proof:
  Fact key : ∃ M, ∀ x ∈ [a, b], -f x ≤ M by
    Fact F2 : ∀ x ∈ [a, b], (fun x ↦ -f x) is continuous at x by
      Fix x₀ ∈ [a, b]
      Since ∀ x ∈ [a, b], f is continuous at x and x₀ ∈ [a, b] we get h1 : f is continuous at x₀
      Since f is continuous at x₀ we get h2 : (fun x ↦ -f x) is continuous at x₀
      We conclude by hypothesis
    Since ∀ x ∈ [a, b], (fun x ↦ -f x) is continuous at x and ∀ x ∈ [a, b], (fun x ↦ -f x) is continuous at x we get h3 : ∀ x ∈ [a, b], (fun x ↦ -f x) is continuous at x
    Since ∀ x ∈ [a, b], (fun x ↦ -f x) is continuous at x we get h4 : ∃ M, ∀ x ∈ [a, b], -f x ≤ M
    We conclude by hypothesis
  Since ∃ M, ∀ x ∈ [a, b], -f x ≤ M we get M such that hM : ∀ x ∈ [a, b], -f x ≤ M
  Set m := -M
  Let's prove that ∃ m, ∀ x ∈ [a, b], m ≤ f x
  Let's prove that m works
  Fix x ∈ [a, b]
  Since ∀ x ∈ [a, b], -f x ≤ M and x ∈ [a, b] we get h1 : -f x ≤ M
  Since -f x ≤ M we get h2 : f x ≥ -M
  Since f x ≥ -M we get h3 : f x ≥ m
  We conclude by hypothesis
QED

Exercise "12.10 Every continuous function on a nonempty closed interval
admits a maximum."
  Given: {a b : ℝ} {f : ℝ → ℝ}
  Assume: (hab : a ≤ b) (hf : ∀ x ∈ [a, b], f is continuous at x)
  Conclusion: ∃ x₀ ∈ [a, b], ∀ x ∈ [a, b], f x ≤ f x₀
Proof:
  Since ∀ x ∈ [a, b], f is continuous at x
    we get m such that hm : ∀ x ∈ [a, b], m ≤ f x
  Since ∀ x ∈ [a, b], f is continuous at x
    we get M such that hM : ∀ x ∈ [a, b], f x ≤ M
  Set A := {y | ∃ x ∈ [a, b], y = f x}
  Fact step1 : ∃ y₀ ∈ [m, M], y₀ is the supremum of A by
    Fact nonempty : ∃ y, y ∈ A by
      Let's prove that f a works
      Let's prove that ∃ x ∈ [a, b], f a = f x
      Let's prove that a works
      It suffices to prove that a ≤ a ∧ a ≤ b ∧ f a = f a
      Let's first prove that a ≤ a
      We compute
      Let's now prove that a ≤ b ∧ f a = f a
      Let's first prove that a ≤ b
      We conclude by hypothesis
      Let's now prove that f a = f a
      We compute
    Fact included : A ⊆ [m, M] by
      Fix y : ℝ
      Assume hy : y ∈ A
      Since y ∈ A we get x such that hx : x ∈ [a, b] and hyx : y = f x
      Since ∀ x ∈ [a, b], m ≤ f x and x ∈ [a, b] we get h1 : m ≤ f x
      Since ∀ x ∈ [a, b], f x ≤ M and x ∈ [a, b] we get h2 : f x ≤ M
      Since y = f x and m ≤ f x we get h3 : m ≤ y
      Since y = f x and f x ≤ M we get h4 : y ≤ M
      It suffices to prove that m ≤ y ∧ y ≤ M
      Let's first prove that m ≤ y
      We conclude by hypothesis
      Let's now prove that y ≤ M
      We conclude by hypothesis
    Since ∃ y, y ∈ A and A ⊆ [m, M] we conclude that ∃ y₀ ∈ [m, M], y₀ is the supremum of A
  Since ∃ y₀ ∈ [m, M], y₀ is the supremum of A
    we get y₀ such that
      y_mem : y₀ ∈ [m, M]
      and y_sup : y₀ is the supremum of A
  Since y₀ is the supremum of A we get y_maj : y₀ bounds from above A
  Since y₀ is the supremum of A we get u : ℕ → ℝ such that
    lim_u : u tends to y₀
    and u_mem : ∀ n, u n ∈ A
  Since ∀ n, u n ∈ A
    we choose v : ℕ → ℝ such that
      v_mem : ∀ n, v n ∈ [a, b]
      and hufv : ∀ n, u n = f (v n)
  Since ∀ n, u n = f (v n) we get hu_eq : u = f ∘ v
  By bolzano_weierstrass using that ∀ n, v n ∈ [a, b]
    we get
      (c : ℝ) (c_mem : c ∈ [a, b])
      (φ : ℕ → ℕ) (φ_extr : φ is an extraction)
      (lim_vφ : v ∘ φ tends to c)
  Since ∀ x ∈ [a, b], f is continuous at x and c ∈ [a, b] we get hc : f is continuous at c
  Since f is continuous at c and v ∘ φ tends to c we get h1 : f ∘ (v ∘ φ) tends to f c
  Since u = f ∘ v and u tends to y₀ we get h2 : f ∘ v tends to y₀
  By limite_extraction_si_limite applied to h2 using that φ is an extraction
    we get h3 : (f ∘ v) ∘ φ tends to y₀
  Since (f ∘ v) ∘ φ tends to y₀ we get h4 : f ∘ (v ∘ φ) tends to y₀
  Since f ∘ (v ∘ φ) tends to f c and f ∘ (v ∘ φ) tends to y₀ we get h5 : f c = y₀
  Let's prove that c works
  It suffices to prove that c ∈ [a, b] ∧ ∀ x ∈ [a, b], f x ≤ f c
  Let's first prove that c ∈ [a, b]
  We conclude by hypothesis
  Let's now prove that ∀ x ∈ [a, b], f x ≤ f c
  Fix x ∈ [a, b]
  Fact hxA : f x ∈ A by
    Let's prove that x works
    It suffices to prove that x ∈ [a, b] ∧ f x = f x
    Let's first prove that x ∈ [a, b]
    We conclude by hypothesis
    Let's now prove that f x = f x
    We compute
  Since y₀ bounds from above A and f x ∈ A we get h6 : f x ≤ y₀
  Since f c = y₀ and f x ≤ y₀ we conclude that f x ≤ f c
QED

Exercise "12.11 The Intermediate Value Theorem"
  Given: (f : ℝ → ℝ)
  Assume: (hf : ∀ x, f is continuous at x)
          (h₀ : f 0 < 0)
          (h₁ : f 1 > 0)
  Conclusion: ∃ x₀ ∈ [0, 1], f x₀ = 0
Proof:
  Set A := {x | x ∈ [0, 1] ∧ f x < 0}
  Fact ex_x₀ : ∃ x₀ ∈ [0, 1], x₀ is the supremum of A by
    Fact nonempty : ∃ x, x ∈ A by
      Let's prove that 0 works
      It suffices to prove that ((0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1) ∧ f 0 < 0
      Let's first prove that (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1
      Let's first prove that (0 : ℝ) ≤ 0
      We compute
      Let's now prove that (0 : ℝ) ≤ 1
      We compute
      Let's now prove that f 0 < 0
      We conclude by hypothesis
    Fact included : A ⊆ [0, 1] by
      Fix x : ℝ
      Assume hx : x ∈ A
      Since x ∈ A we get hx' : x ∈ [0, 1] and hfx : f x < 0
      We conclude by hypothesis
    Since ∃ x, x ∈ A and A ⊆ [0, 1] we conclude that ∃ x₀ ∈ [0, 1], x₀ is the supremum of A
  Since ∃ x₀ ∈ [0, 1], x₀ is the supremum of A
    we get x₀ such that
      x₀_mem : x₀ ∈ [0, 1]
      and x₀_sup : x₀ is the supremum of A
  Let's prove that x₀ works
  Since x₀ ∈ [0, 1] it suffices to prove that f x₀ = 0
  Fact fx₀_le : f x₀ ≤ 0 by
    Since x₀ is the supremum of A we get u : ℕ → ℝ such that
      lim_u : u tends to x₀
      and u_mem : ∀ n, u n ∈ A
    Since ∀ x, f is continuous at x we get hfx₀ : f is continuous at x₀
    Since f is continuous at x₀ and u tends to x₀ we get lim_fu : f ∘ u tends to f x₀
    Fact neg : ∀ n, (f ∘ u) n ≤ 0 by
      Fix n : ℕ
      Since ∀ n, u n ∈ A we get h1 : u n ∈ A
      Since u n ∈ A we get h2 : u n ∈ [0, 1] and h3 : f (u n) < 0
      Since f (u n) < 0 we get h4 : f (u n) ≤ 0
      We conclude by hypothesis
    Since f ∘ u tends to f x₀ and ∀ n, (f ∘ u) n ≤ 0 we conclude that f x₀ ≤ 0
  Fact x₀_lt : x₀ < 1 by
    Assume for contradiction H : x₀ ≥ 1
    Since x₀ ∈ [0, 1] we get h1 : 0 ≤ x₀ and h2 : x₀ ≤ 1
    Since x₀ ≤ 1 and x₀ ≥ 1 we get h3 : x₀ = 1
    Since x₀ = 1 and f x₀ ≤ 0 we get h4 : f 1 ≤ 0
    Since f 1 ≤ 0 and f 1 > 0 we get h5 : (0 : ℝ) < 0
    Since (0 : ℝ) < 0 we conclude that False
  Since f x₀ ≤ 0 it suffices to prove that f x₀ ≥ 0
  Fact inside' : ∃ N : ℕ, ∀ n ≥ N, x₀ + 1/(n+1) ∈ [0, 1] by
    Fact inside'' : ∃ N : ℕ, ∀ n ≥ N, 1/(n+1) ≤ 1 - x₀ by
      Since x₀ < 1 we get h1 : 1 - x₀ > 0
      We conclude by limite_inv_succ applied to 1 - x₀ using that 1 - x₀ > 0
    Since ∃ N : ℕ, ∀ n ≥ N, 1/(n+1) ≤ 1 - x₀ we get N : ℕ such that
      hN : ∀ n ≥ N, 1/(n+1) ≤ 1 - x₀
    Let's prove that N works
    Fix n ≥ N
    Since ∀ n ≥ N, 1/(n+1) ≤ 1 - x₀ and n ≥ N we get h2 : 1/(n+1) ≤ 1 - x₀
    Since x₀ ∈ [0, 1] we get h3 : 0 ≤ x₀ and h4 : x₀ ≤ 1
    Since 1/(n + 1) > 0 we get h5 : 1/(n+1) ≥ 0
    It suffices to prove that 0 ≤ x₀ + 1/(n+1) ∧ x₀ + 1/(n+1) ≤ 1
    Let's first prove that 0 ≤ x₀ + 1/(n+1)
    Calc
      0 ≤ x₀ since 0 ≤ x₀
      _ ≤ x₀ + 1/(n+1) since 1/(n+1) ≥ 0
    Let's now prove that x₀ + 1/(n+1) ≤ 1
    Calc
      x₀ + 1/(n+1) ≤ x₀ + (1 - x₀) since 1/(n+1) ≤ 1 - x₀
      _ = 1 by computation
  Since ∃ N : ℕ, ∀ n ≥ N, x₀ + 1/(n+1) ∈ [0, 1]
    we get N : ℕ such that
      hN : ∀ n ≥ N, x₀ + 1/(n+1) ∈ [0, 1]
  Fact not_in : ∀ n : ℕ, x₀ + 1/(n+1) ∉ A by
    Fix n : ℕ
    Assume hA : x₀ + 1/(n+1) ∈ A
    Since x₀ is the supremum of A we get x₀_maj : x₀ bounds from above A
    Since x₀ bounds from above A and x₀ + 1/(n+1) ∈ A we get h1 : x₀ + 1/(n+1) ≤ x₀
    Since 1/(n + 1) > 0 we get h2 : x₀ < x₀ + 1/(n+1)
    Since x₀ + 1/(n+1) ≤ x₀ and x₀ < x₀ + 1/(n+1) we get h3 : x₀ < x₀
    Since x₀ < x₀ we conclude that False
  Set w := fun n : ℕ ↦ x₀ + 1/(n+1)
  Fact lim_w : w tends to x₀ by
    We conclude by lim_plus_un_sur applied to x₀
  Since ∀ x, f is continuous at x we get hfx₀ : f is continuous at x₀
  Since f is continuous at x₀ and w tends to x₀ we get lim_fw : f ∘ w tends to f x₀
  Fact pos : ∃ N : ℕ, ∀ n ≥ N, 0 ≤ (f ∘ w) n by
    Let's prove that N works
    Fix n ≥ N
    Assume for contradiction H : (f ∘ w) n < 0
    Since (f ∘ w) n < 0 we get h1 : f (x₀ + 1/(n+1)) < 0
    Since ∀ n ≥ N, x₀ + 1/(n+1) ∈ [0, 1] and n ≥ N we get h2 : x₀ + 1/(n+1) ∈ [0, 1]
    Fact h3 : x₀ + 1/(n+1) ∈ A by
      It suffices to prove that x₀ + 1/(n+1) ∈ [0, 1] ∧ f (x₀ + 1/(n+1)) < 0
      Let's first prove that x₀ + 1/(n+1) ∈ [0, 1]
      We conclude by hypothesis
      Let's now prove that f (x₀ + 1/(n+1)) < 0
      We conclude by hypothesis
    Since ∀ n : ℕ, x₀ + 1/(n+1) ∉ A we get h4 : x₀ + 1/(n+1) ∉ A
    Since x₀ + 1/(n+1) ∈ A and x₀ + 1/(n+1) ∉ A we conclude that False
  Since f ∘ w tends to f x₀ and ∃ N : ℕ, ∀ n ≥ N, 0 ≤ (f ∘ w) n we conclude that f x₀ ≥ 0
QED
