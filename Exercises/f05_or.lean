import ProofsWithLean.Lib
setup_env

/-
# File 5: Disjunctions
-/

/-
From two statements `P` and `Q`, we can form the statement `P v Q`, which reads “P or Q”.

To prove a statement of this form directly, you need to prove `P` or prove `Q`.
To do this, we use the command `Let's prove that` (this is the same syntax as
when we simply want to facilitate reading by recalling the current goal).
-/
Example "First example of disjunction."
  Given:
  Assume:
  Conclusion: 2^3 = 3 ∨ 2^3 = 8
Proof:
  Let's prove that 2^3 = 8
  We compute
QED

/-
Note that such a proof requires courageous and irreversible action. Announcing
the wrong proof can lead to a dead end.
In the above proof, for example, starting with
Let's prove that 2^3 = 3
is a logically valid move, but leads to a dead end.
-/

Exercise "05.1 Proving a disjunction"
  Given:
  Assume:
  Conclusion: 1 + 1 = 2 ∨ 1 + 3 = 17
Proof:
  Let's prove that 1 + 1 = 2
  We compute
QED

/-
To use a hypothesis of the form `P v Q` to prove a goal `R`, we do what
is called a proof by cases. The proof splits into two branches, one
in which we assume `P` and prove `R` (i.e. prove `P ⇒ R`) and the
other in which we assume `Q` and prove `R` (i.e. prove `Q ⇒ R`).
Note that the goal is the same in both branches: it's the starting goal `R`.

To do this, we use the command
`We discuss depending on whether P or Q`.
This command checks that the `P v Q` disjunction is known, then performs the
proof by cases.
-/
Example "Proof by cases"
  Given: (a : ℝ)
  Assume: (h : a = 2 ∨ a = -2)
  Conclusion: a^2 = 4
Proof:
  We discuss depending on whether a = 2 or a = -2
  Assume ha : a = 2
  Calc
    a^2 = 2^2 since a = 2
    _   = 4   by computation
  Assume ha : a = -2
  Calc
    a^2 = (-2)^2 since a = -2
    _   = 4      by computation
QED

Exercise "05.2 Proof by cases"
  Given: (a : ℝ)
  Assume: (h : a = 2 ∨ a = -3)
  Conclusion: a^2 + a = 6
Proof:
  We discuss depending on whether a = 2 or a = -3
  Assume ha : a = 2
  Calc
    a^2 + a = 2^2 + 2 since a = 2
    _ = 6 by computation
  Assume ha : a = -3
  Calc
    a^2 + a = (-3)^2 + (-3) since a = -3
    _ = 6 by computation
QED

/-
In the previous examples, the statement involving a disjunction was a local
hypothesis. The course also has a database of results whose conclusion is a
disjunction. For instance

`∀ x y : ℝ, x * y = 0 ⇒ x = 0 v y = 0`.

As on paper, you can implicitly invoke these results (which will be mentioned
in due course before the exercises). Lean will automatically search for the
premise `x * y = 0` among the assumptions.
-/

Example "Implicit use of a disjunction."
  Given: (x : ℝ)
  Assume: (hx : (x - 1) * (x + 1) = 0)
  Conclusion: x^2 = 1
Proof:
  We discuss depending on whether x - 1 = 0 or x + 1 = 0
  Assume h : x - 1 = 0
  Let's prove that x^2 = 1 -- this line is optional but helps reading
  Calc
    x^2 = 1^2 since x = 1
    _   = 1 by computation
  Assume h : x + 1 = 0
  Let's prove that x^2 = 1 -- this line is optional but helps reading
  Calc
    x^2 = (-1)^2 since x = -1
    _   = 1 by computation
QED

/-
Let's now look at examples that successively use and prove a disjunction.
The use of a disjunction creates a branch in the proof and the
strategic decision to prove the goal disjunction depends on the current
branch.

We take this opportunity to get to know the command
`Fact name: ... by`
command, which introduces a new assertion with no direct link to the current
goal. After proving it in an indented command block, this fact becomes
available for proof of the current goal, with the given name.
-/

Example "A disjunction proven after a proof by cases."
  Given: (a b : ℝ)
  Assume:
  Conclusion: a = a*b ⇒ a = 0 ∨ b = 1
Proof:
  Assume hyp : a = a*b
  -- At this stage, we need to prove either a = 0 or b = 1
  -- But it’s impossible to decide between those two options.
  -- We need to use the assumption to perform a proof by cases.
  Fact H : a*(1 - b) = 0 by
    -- In this code block, we need to prove that a*(1 - b) = 0
    Calc a*(1 - b) = a - a*b by computation
         _         = 0       since a = a*b
  -- We can now use the new fact `H : a * (1 - b) = 0`
  -- in `We discuss …`
  We discuss depending on whether a = 0 or 1 - b = 0
  Assume h : a = 0
  -- Now we are ready to take side
  Let's prove that a = 0 -- this line is an irreversible decision
  We conclude by hypothesis
  Assume h : 1 - b = 0
  -- In that case we decide to prove the other conclusion.
  Let's prove that b = 1 -- this line is an irreversible decision
  Since 1 - b = 0 we conclude that b = 1
QED

Exercise "05.3 A disjunction proven after a proof by cases."
  Given: (x y : ℝ)
  Assume:
  Conclusion: x^2 = y^2 ⇒ x = y ∨ x = -y
Proof:
  Assume hxy: x^2 = y^2
  Fact H: (x+y)*(x-y)=0 by
    Calc
      (x+y)*(x-y)=x^2-y^2 by computation
      _ = 0 since x^2=y^2
  We discuss depending on whether x+y=0 or x-y=0
  Assume hplus: x+y=0
  Let's prove that x=-y
  Since x+y=0 we conclude that x=-y
  Assume hminus: x-y=0
  Let's prove that x=y
  Since x-y=0 we conclude that x=y
QED

/-
The following exercise uses the notions of even and odd for integers.

By definition, a relative integer `n` is even if `∃ k, n = 2*k`.
By definition, a relative integer `n` is odd if `∃ k, n = 2*k + 1`.

It may therefore be useful to review the existential quantifier file.

We could use that the disjunction database contains the statement:
`∀ n, n is even v n is odd`.
-/
Exercise-lemma mul_succ_pair "05.4 n*[n+1] is always even"
  Given: (n : ℤ)
  Assume:
  Conclusion: n*(n+1) is even
Proof:
  We discuss depending on whether n is even or n is odd
  Assume he: n is even
  Since n is even we get k such that hk: n = 2*k
  Let's prove that ∃ m, n*(n+1) = 2*m
  Let's prove that k*(2*k+1) works
  Calc
    n*(n+1) = (2*k)*(2*k+1) since n = 2*k
    _ = 2*(k*(2*k+1)) by computation
  Assume he: n is odd
  Since n is odd we get k such that hk: n = 2*k+1
  Let's prove that ∃ m, n*(n+1) = 2*m
  Let's prove that (k+1)*(2*k+1) works
  Calc
    n*(n+1) = (2*k+1)*((2*k+1)+1) since n = 2*k+1
    _ = 2*((k+1)*(2*k+1)) by computation
QED

/-
The previous exercise is an exercise-lemma, which means that its result has
been added to the database of usable results without naming them. So, if the
context of a proof includes an integer `p`, we can write
```
  Since p*(p + 1) is even we get l such that hl : p*(p + 1) = 2*l
```
without justifying why `p*(p + 1)` is even.

You may wish to revisit the file on implication and equivalence to remember how
to prove an equivalence seen as a double implication.
-/

Exercise "05.5 An integer is even if and only if its square is even."
  Given: (n : ℤ)
  Assume:
  Conclusion: n is even ⇔ n^2 is even
Proof:
  Let's first prove that n is even ⇒ n^2 is even
  Assume he: n is even
  Since n is even we get k such that hk: n = 2*k
  Let's prove that ∃ m, n^2=2*m
  Let's prove that 2*k^2 works
  Calc
    n^2 = (2*k)^2 since n = 2*k
    _ = 2*(2*k^2) by computation
  Let's now prove that n^2 is even ⇒ n is even
  Assume he2: n^2 is even
  Since n^2 is even we get m such that hm: n^2 = 2*m
  Since n*(n+1) is even we get k such that hkn: n*(n+1)=2*k
  Let's prove that ∃ l, n=2*l
  Let's prove that k-m works
  Calc
    n = n*(n+1) - n^2 by computation
    _ = 2*k - n^2 since n*(n+1)=2*k
    _ = 2*k - 2*m since n^2 = 2*m
    _ = 2*(k-m) by computation
QED

/-
We're now going to combine the universal quantifier, equivalence and disjunction.

The disjunction database in the course contains the statement
`∀ x y, x ≤ y ⇒ x = y v x < y`.
-/

Exercise "05.6 A characterization of non-decreasing functions."
  Given: (f : ℝ → ℝ)
  Assume:
  Conclusion: f is non-decreasing ⇔ (∀ x y, x < y ⇒ f x ≤ f y)
Proof:
  Let's first prove that f is non-decreasing ⇒ ∀ x y, x < y ⇒ f x ≤ f y
  Assume hnd: f is non-decreasing
  Fix x : ℝ
  Fix y : ℝ
  Assume hxy: x < y
  Since x < y we get hle: x ≤ y
  Since f is non-decreasing and x ≤ y we get hf: f x ≤ f y
  We conclude by hf
  Let's now prove that (∀ x y, x < y ⇒ f x ≤ f y) ⇒ f is non-decreasing
  Assume hleq: ∀ x y, x < y ⇒ f x ≤ f y
  Fix a : ℝ
  Fix b : ℝ
  Assume hab: a ≤ b
  We discuss depending on whether a = b or a < b
  Assume heq: a = b
  Let's prove that f a ≤ f b
  Since a = b we get hf: f a = f b
  We conclude by hf
  Assume hlt: a < b
  Let's prove that f a ≤ f b
  Since a < b and (∀ x y, x < y ⇒ f x ≤ f y) we get hf: f a ≤ f b
  We conclude by hf
QED
