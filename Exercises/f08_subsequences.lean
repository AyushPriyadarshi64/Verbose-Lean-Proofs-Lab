import ProofsWithLean.Lib
setup_env

open m154
/-
# File 8: Subsequences, cluster points and Cauchy sequences.
-/

/-
This file continues the study of elementary real analysis, covering
subsequences, cluster points and Cauchy sequences. There are no new Lean commands
to learn. However, the exercises are on the whole a little more difficult
mathematically than in File 7. It is therefore pointless to work on this file
if file 7 is not firmly understood.

Some potentially useful lemmas are recalled. The commands `Since` and
`It suffices to prove that` and the justification `since` for computation steps
know the lemma

`∀ x y |x| ≤ y ↔ -y ≤ x ∧ x ≤ y`

The command `We compute` and the justification `by computation` know the lemmas

`∀ x y, |x + y| ≤ |x| + |y|`

`∀ x y z, |x - y| ≤ |x - z| + |z - y|`

`∀ x y, |x - y| = |y - x|`

`∀ p q r, r ≥ max p q  ⇒ r ≥ p ∧ r ≥ q`

`∀ p q, max p q ≥ p`

`∀ p q, max p q ≥ q`


We also recall the definition:

`u tends to l : ∀ ε > 0, ∃ N, ∀ n ≥ N, |u n - l| ≤ ε`

Given a function `φ : ℕ → ℕ`, we say that `φ is an extraction` if it is
increasing:
`∀ n m, n < m → φ n < φ m`

The commands `Since` and `It suffices to prove that` and the `since`
justification of the computation steps know the following lemma (its proof is
an immediate induction).

`φ is an extraction ⇒ ∀ n, n ≤ φ n`

as well as the result

`u tends to l ∧ u tends to l' ⇒ l = l `

proven in the previous file.

For the following exercise, it's also useful to remember that the notation
`∃ n ≥ N, P n` is short for `∃ n, n ≥ N ∧ P n`.
-/

Exercise-lemma extraction_superieur
  "08.1 If `φ` is an extraction then it takes arbitrarily large value
        for arbitrarily large indices."
  Given: {φ : ℕ → ℕ}
  Assume: (h : φ is an extraction)
  Conclusion: ∀ N N', ∃ n ≥ N', φ n ≥ N
Proof:
  Fix N N'
  We discuss depending on whether N' ≥ N or N' ≤ N
  Assume hge: N' ≥ N
  Let's prove that ∃ n ≥ N', φ n ≥ N
  Let's prove that N' works
  Since φ is an extraction we get hN': N' ≤ φ N'
  Let's first prove that N' ≥ N'
  We compute
  Let's now prove that φ N' ≥ N
  Since N' ≥ N and N' ≤ φ N' we conclude that φ N' ≥ N
  Assume hlt: N' ≤ N
  Let's prove that ∃ n ≥ N', φ n ≥ N
  Let's prove that N works
  Let's first prove that N ≥ N'
  We conclude by hypothesis
  Let's now prove that φ N ≥ N
  Since φ is an extraction we get hN: N ≤ φ N
  We conclude by hypothesis
QED

/-
The preceding exercise is an exercise-lemma, so you can invoke it implicitly in
the following proofs.

A real `a` is a cluster point of a sequence `u` if there exists a sequence
extracted from `u` that tends to `a`:

`a is a cluster point of u : ∃ φ, φ is an extraction ∧ (u ∘ φ) tends to a'
-/

Exercise-lemma cluster_pt_values
  "08.2 If `a` is a cluster point of `u` then there are values of
  `u` arbitrarily close to `a` for arbitrarily large indices."
  Given: {u : ℕ → ℝ} {a : ℝ}
  Assume: (hyp : a is a cluster point of u)
  Conclusion: ∀ ε > 0, ∀ N, ∃ n ≥ N, |u n - a| ≤ ε
Proof:
  Fix ε > 0
  Fix N
  Since a is a cluster point of u we get φ such that hφ: φ is an extraction
    and hlim: (u ∘ φ) tends to a
  Since (u ∘ φ) tends to a and ε > 0 we get N' such that hN' : ∀ n ≥ N', |u (φ n) - a| ≤ ε
  We discuss depending on whether N' ≥ N or N' ≤ N
  Assume hge: N' ≥ N
  Since φ is an extraction we get hN'': N' ≤ φ N'
  Let's prove that ∃ n ≥ N, |u n - a| ≤ ε
  Let's prove that φ N' works
  Let's first prove that φ N' ≥ N
  Since φ N' ≥ N' and N' ≥ N we conclude that φ N' ≥ N
  Let's now prove that |u (φ N') - a| ≤ ε
  Since (∀ n ≥ N', |u (φ n) - a| ≤ ε) and N' ≥ N' we get hε: |u (φ N') - a| ≤ ε
  We conclude by hypothesis
  Assume hlt: N' ≤ N
  Since φ is an extraction we get hN: N ≤ φ N
  Let's prove that ∃ n ≥ N, |u n - a| ≤ ε
  Let's prove that φ N works
  Let's first prove that φ N ≥ N
  We conclude by hypothesis
  Let's now prove that |u (φ N) - a| ≤ ε
  Since (∀ n ≥ N', |u (φ n) - a| ≤ ε) and N ≥ N' we get hε: |u (φ N) - a| ≤ ε
  We conclude by hypothesis
QED

Exercise-lemma limit_extraction_of_limit
  "08.3 If `u` tends to `l` then all its subsequences tend to `l`."
  Given: {u : ℕ → ℝ} {φ : ℕ → ℕ} {l : ℝ}
  Assume: (h : u tends to l) (hφ : φ is an extraction)
  Conclusion:  u ∘ φ tends to l
Proof:
  Fix ε > 0
  Since u tends to l and ε > 0 we get N such that hN : ∀ n ≥ N, |u n - l| ≤ ε
  Let's prove that N works
  Fix N' ≥ N
  Since φ is an extraction we get hφN: N ≤ φ N
  It suffices to prove that |u (φ N') - l| ≤ ε
  Since ∀ n ≥ N, |u n - l| ≤ ε it suffices to prove that φ N' ≥ N
  Since N' ≥ N and φ N' ≥ N' we conclude that φ N' ≥ N
QED

Exercise-lemma cluster_pt_lim
  "08.4 If a sequence `u` tends to `l` then it has no other cluster point."
  Given: {u : ℕ → ℝ} {l a : ℝ}
  Assume: (hl : u tends to l) (ha : a is a cluster point of u)
  Conclusion: a = l
Proof:
  Since a is a cluster point of u we get φ such that hφ: φ is an extraction
    and hlim: (u ∘ φ) tends to a
  Since u tends to l and φ is an extraction we get hlim': (u ∘ φ) tends to l
  Since (u ∘ φ) tends to a and (u ∘ φ) tends to l we conclude that a = l
QED

/-
A sequence `u` is Cauchy if its values are arbitrarily close to each other for
sufficiently large indices:

`u is Cauchy : ∀ ε > 0, ∃ N, ∀ p ≥ N, ∀ q ≥ N, |u p - u q| ≤ ε`
-/

Exercise-lemma cauchy_of_tendsto
  "08.5 If a sequence `u` converges then it is Cauchy."
  Given: {u : ℕ → ℝ}
  Assume:
  Conclusion: (∃ l, u tends to l) → u is Cauchy
Proof:
  Assume hul: ∃ l, u tends to l
  Since ∃ l, u tends to l we get l such that hl: u tends to l
  Fix ε > 0
  Since u tends to l and ε/2 > 0 we get N such that hN : ∀ n ≥ N, |u n - l| ≤ ε/2
  Let's prove that ∃ N, ∀ p ≥ N, ∀ q ≥ N, |u p - u q| ≤ ε
  Let's prove that N works
  Fix p ≥ N
  Fix q ≥ N
  Since ∀ n ≥ N, |u n - l| ≤ ε/2 and p ≥ N we get hup: |u p - l| ≤ ε/2
  Since ∀ n ≥ N, |u n - l| ≤ ε/2 and q ≥ N we get huq: |u q - l| ≤ ε/2
  Calc
    |u p - u q| = |(u p - l) + (l - u q)| by computation
    _ ≤ |u p - l| + |l - u q| by computation
    _ = |u p - l| + |u q - l| by computation
    _ ≤ ε/2 + |u q - l| since |u p - l| ≤ ε/2
    _ ≤ ε/2 + ε/2 since |u q - l| ≤ ε/2
    _ = ε by computation
QED

/-
In the following exercise, we can use the statement proven above:

`a is a cluster point of u ⇒ ∀ ε > 0, ∀ N, ∃ n ≥ N, |u n - a| ≤ ε`
-/

-- The earlier proof of 08.6 (commented out below) was too long.
-- Later on discovered a shorter proof which uses 08.2 and solves 08.6 more elegantly.

Exercise "08.6
  If a Cauchy sequence `u` admits a cluster point `l` then it tends to `l`."
  Given: (u : ℕ → ℝ) (l : ℝ)
  Assume: (hu : u is Cauchy) (hl :  l is a cluster point of u)
  Conclusion: u tends to l
Proof:
  -- Fix ε > 0
  -- Since u is Cauchy and ε/2 > 0 we get N such that hN : ∀ p ≥ N, ∀ q ≥ N, |u p - u q| ≤ ε/2
  -- Since l is a cluster point of u we get φ such that hφ: φ is an extraction
  --   and hlim: (u ∘ φ) tends to l
  -- Since (u ∘ φ) tends to l and ε/2 > 0 we get N' such that hN' : ∀ n ≥ N', |u (φ n) - l| ≤ ε/2
  -- Since φ is an extraction we get hφN: N' ≤ φ N'
  -- Let's prove that ∃ N₀, ∀ n ≥ N₀, |u n - l| ≤ ε
  -- We discuss depending on whether N ≤ φ N' or N ≥ φ N'
  -- Assume hge: N ≤ φ N'
  -- Let's prove that ∃ N₀, ∀ n ≥ N₀, |u n - l| ≤ ε
  -- Let's prove that φ N' works
  -- Fix n ≥ φ N'
  -- Since N ≤ φ N' and n ≥ φ N' we get hnp: n ≥ N
  -- Since ∀ p ≥ N, ∀ q ≥ N, |u p - u q| ≤ ε/2 and n ≥ N we get hup: ∀ q ≥ N, |u n - u q| ≤ ε/2
  -- Since ∀ q ≥ N, |u n - u q| ≤ ε/2 and φ N' ≥ N we get huq: |u n - u (φ N')| ≤ ε/2
  -- Since ∀ n ≥ N', |u (φ n) - l| ≤ ε/2 and N' ≥ N' we get hε: |u (φ N') - l| ≤ ε/2
  -- Calc
  --   |u n - l| = |(u n - u (φ N')) + (u (φ N') - l)| by computation
  --   _ ≤ |u n - u (φ N')| + |u (φ N') - l| by computation
  --   _ ≤ ε/2 + |u (φ N') - l| since |u n - u (φ N')| ≤ ε/2
  --   _ ≤ ε/2 + ε/2 since |u (φ N') - l| ≤ ε/2
  --   _ = ε by computation
  -- Assume hlt: N ≥ φ N'
  -- Let's prove that ∃ N₀, ∀ n ≥ N₀, |u n - l| ≤ ε
  -- Let's prove that φ N works
  -- Fix n ≥ φ N
  -- Since φ is an extraction we get hφN2: N ≤ φ N
  -- Since n ≥ φ N and N ≤ φ N we get hnp: n ≥ N
  -- Since ∀ p ≥ N, ∀ q ≥ N, |u p - u q| ≤ ε/2 and n ≥ N we get hup: ∀ q ≥ N, |u n - u q| ≤ ε/2
  -- Since ∀ q ≥ N, |u n - u q| ≤ ε/2 and φ N ≥ N we get huq: |u n - u (φ N)| ≤ ε/2
  -- Since ∀ n ≥ N', |u (φ n) - l| ≤ ε/2 and N ≥ N' we get hε: |u (φ N) - l| ≤ ε/2
  -- Calc
  --   |u n - l| = |(u n - u (φ N)) + (u (φ N) - l)| by computation
  --   _ ≤ |u n - u (φ N)| + |u (φ N) - l| by computation
  --   _ ≤ ε/2 + |u (φ N) - l| since |u n - u (φ N)| ≤ ε/2
  --   _ ≤ ε/2 + ε/2 since |u (φ N) - l| ≤ ε/2
  --   _ = ε by computation
  Since l is a cluster point of u we get h1: ∀ ε > 0, ∀ N, ∃ n ≥ N, |u n - l| ≤ ε
  Fix ε > 0
  Since u is Cauchy and ε/2 > 0 we get N₀ such that hN : ∀ p ≥ N₀, ∀ q ≥ N₀, |u p - u q| ≤ ε/2
  Since (∀ ε > 0, ∀ (N : ℕ), ∃ n ≥ N, |u n - l| ≤ ε) and ε/2 > 0 we get h2: ∀ (N : ℕ), ∃ n ≥ N, |u n - l| ≤ ε/2
  Since (∀ (N : ℕ), ∃ n ≥ N, |u n - l| ≤ ε/2) we get n₀ such that hn: n₀ ≥ N₀ and hε: |u n₀ - l| ≤ ε/2
  Let's prove that N₀ works
  Fix N' ≥ N₀
  Since (∀ p ≥ N₀, ∀ q ≥ N₀, |u p - u q| ≤ ε / 2) and n₀ ≥ N₀ we get hup: ∀ q ≥ N₀, |u n₀ - u q| ≤ ε/2
  Since ∀ q ≥ N₀, |u n₀ - u q| ≤ ε/2 and N' ≥ N₀ we get huq: |u n₀ - u N'| ≤ ε/2
  Calc
    |u N' - l| = |(u N' - u n₀) + (u n₀ - l)| by computation
    _ ≤ |u N' - u n₀| + |u n₀ - l| by computation
    _ = |u n₀ - u N'| + |u n₀ - l| by computation
    _ ≤ ε/2 + |u n₀ - l| since |u n₀ - u N'| ≤ ε/2
    _ ≤ ε/2 + ε/2 since |u n₀ - l| ≤ ε/2
    _ = ε by computation
QED
