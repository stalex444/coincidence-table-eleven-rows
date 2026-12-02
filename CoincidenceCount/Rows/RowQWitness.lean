module
public import CoincidenceCount.Gen.Left
public import CoincidenceCount.Rows.RowQ
public import CoincidenceCount.Rows.RowQWitnessData

@[expose] public section
/-!
# CoincidenceCount.Rows.RowQWitness

THE WITNESS OF THE AUTHOR'S CERTIFICATE for f = X⁴ − X − 1, checked by the kernel and used.
The certificate is that of Theorem 1 of the author's unpublished draft "Bernoulli convolutions at the Pisot
gateway of xⁿ = x + 1" (17 July 2026).
The author's certificate exhibits a strictly positive integer vector `v` and rationals `θ < μ` with
`θ·v ≤ Aᵀv ≤ μ·v` entrywise, `A` the edge-weight matrix of the 1253-state graph.  Here:
  * `authorV`, `thNum/thDen` (CoincidenceCount/Rows/RowQWitnessData.lean) and `p/q` (CoincidenceCount/Rows/RowQData.lean)
    are the vector `v`, the θ and the μ of the author's certificate, unchanged;
  * `(Aᵀv)(j) = 2v(pred j 0) + v(pred j 1) + v(pred j (-1))`, the sum over the three predecessors of `j`
    under the step map of the general layer (`predQ` inverts `stepG c · d`: `predQ_step`, `step_predQ`),
    with `v = 0` off the 1253 states;
  * `author_witness_ok` (ONE kernel evaluation): `authorV` has exactly the states of `live`, `v(0) > 0`,
    and both inequalities hold at every state;
  * `Zn_le_by_author_witness`: `qⁿ · Zₙ(f) ≤ pⁿ` derived from the LEFT vector `v` (through
    `ZnOf_le_of_rowOKPT_left`, CoincidenceCount/Gen/Left.lean).  The trap and the archimedean tests are those of
    `row_ok` (CoincidenceCount/Rows/RowQCheck.lean); the weight inequality used is that of the author's certificate.
  * `Zn_lt_by_author_witness`: the row's statement, through that bound.
  * `author_sandwich`: `θⁿ·v(0) ≤ ∑ᵢ v(i)·Wₙ(i) ≤ μⁿ·v(0)`, `Wₙ(i)` the number of weighted `n`-step walks
    from state `i` to `0`.  The lower half is the certificate's lower witness at work; by itself it is NOT a
    lower bound for `Zₙ` (that needs every state to be reachable from `0`: CoincidenceCount/Rows/RowQLower.lean).
The margin of the certificate, `μ + 0.378712 < 4/β`, is `mu_margin` (CoincidenceCount/Rows/RowQ.lean).
Nothing here is compared, and `CoincidenceCount.RowQ.Zn_lt` does not use this file.
-/

open Polynomial

namespace CoincidenceCount.RowQ

/-- The predecessor of `j` under the digit `d`: the state `i` with `X·i + d ≡ j` modulo `f`
(`X⁻¹ = X³ − 1` modulo `X⁴ − X − 1`). -/
def predQ (j : St) (d : ℤ) : St := (j.2.1 - j.1 + d, j.2.2.1, j.2.2.2, j.1 - d)

theorem predQ_step (s : St) (d : ℤ) : predQ (stepG c s d) d = s := by
  obtain ⟨a, b, e, g⟩ := s
  simp only [predQ, stepG, stepXG, c, Prod.mk.injEq]
  omega

theorem step_predQ (s : St) (d : ℤ) : stepG c (predQ s d) d = s := by
  obtain ⟨a, b, e, g⟩ := s
  simp only [predQ, stepG, stepXG, c, Prod.mk.injEq]
  omega

/-- THE WITNESS OF THE AUTHOR'S CERTIFICATE, one kernel evaluation: `authorV` and `live` have the same states, `0` is one of
them with `v(0) > 0`, and at every state `j`:  `q·(Aᵀv)(j) ≤ p·v(j)`  and  `thNum·v(j) ≤ thDen·(Aᵀv)(j)`. -/
theorem author_witness_ok :
    (authorV.all fun s => live.has s) = true ∧ (live.all fun s => authorV.has s) = true
      ∧ authorV.has 0 = true ∧ 0 < authorV.wt 0
      ∧ leftOKT predQ authorV p q = true ∧ lowerOKT predQ authorV thNum thDen = true := by
  decide +kernel

theorem author_sizes : authorV.size = 1253 := by decide +kernel

/-- `qⁿ · Zₙ(f) ≤ pⁿ` from the left vector of the author's certificate. -/
theorem Zn_le_by_author_witness (n : ℕ) : q ^ n * ZnOf (X ^ 4 - X - 1 : ℤ[X]) n ≤ p ^ n := by
  obtain ⟨hsub, hsup, h0, hpos, hleft, -⟩ := author_witness_ok
  rw [f_eq]
  exact ZnOf_le_of_rowOKPT_left c [tR] P trap live p q encl row_ok predQ predQ_step step_predQ
    authorV hsub hsup h0 hpos p q hleft n

/-- The row's statement, through the left vector of the author's certificate (the right vector of `live` is not used for
the weight inequality here; `row_ok` supplies the trap, the tests, and the Taylor test at `4q/p`). -/
theorem Zn_lt_by_author_witness {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (β : K) (hβ : 0 < β) (hroot : β ^ 4 - β - 1 = 0) (n : ℕ) (hn : 1 ≤ n) :
    ((ZnOf (X ^ 4 - X - 1 : ℤ[X]) n : ℕ) : K) < (4 / β) ^ n := by
  have h1 := Zn_le_by_author_witness n
  have hrow := row_ok
  simp only [rowOKPT, Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨⟨⟨⟨-, -⟩, hp⟩, hq⟩, hT⟩ := hrow
  rw [f_eq] at h1 ⊢
  refine ZnOf_lt_of_nat_bound c p q hp hq hT β hβ ?_ n hn h1
  show β ^ 4 + ((0 : ℤ) : K) * β ^ 3 + ((0 : ℤ) : K) * β ^ 2 + ((-1 : ℤ) : K) * β + ((-1 : ℤ) : K) = 0
  push_cast
  linear_combination hroot

/-- The two-sided statement of the witness of the author's certificate, on walk counts: with `Wₙ(i) = fullWalksG c n i`
(weighted `n`-step walks from `i` to `0`) and `wsum c authorV n = ∑ᵢ v(i)·Wₙ(i)` over the 1253 states,
`θⁿ·v(0) ≤ ∑ᵢ v(i)·Wₙ(i) ≤ μⁿ·v(0)`. -/
theorem author_sandwich (n : ℕ) :
    thNum ^ n * authorV.wt 0 ≤ thDen ^ n * wsum c authorV n
      ∧ q ^ n * wsum c authorV n ≤ p ^ n * authorV.wt 0 := by
  obtain ⟨hsub, hsup, h0, -, hleft, hlow⟩ := author_witness_ok
  exact wsum_sandwich_of_rowOKPT c [tR] P trap live p q encl row_ok predQ predQ_step step_predQ
    authorV hsub hsup h0 thNum thDen p q hlow hleft n

/-- `Zₙ` is one term of the weighted sum: `v(0)·Zₙ(f) ≤ ∑ᵢ v(i)·Wₙ(i)`. -/
theorem Zn_le_wsum (n : ℕ) : authorV.wt 0 * ZnOf (X ^ 4 - X - 1 : ℤ[X]) n ≤ wsum c authorV n := by
  obtain ⟨-, -, h0, -, -, -⟩ := author_witness_ok
  rw [f_eq, ZnOf_quartic_eq_fullWalksG]
  have hz : (0 : St) ∈ authorV.keys.toFinset := by
    rw [List.mem_toFinset, STree.mem_keys]
    exact STree.mem_of_has authorV 0 h0
  exact Finset.single_le_sum (f := fun i => authorV.wt i * fullWalksG c n i)
    (fun i _ => Nat.zero_le _) hz

/-- Control: the `θ` of the author's certificate is not an upper constant for its vector, and its `μ` is not a lower one
(the two inequalities are really checked, and `θ < μ`). -/
theorem author_controls : leftOKT predQ authorV thNum thDen = false
    ∧ lowerOKT predQ authorV p q = false ∧ thNum * q < p * thDen := by decide +kernel

/-- Control: the vector of the author's certificate is NOT a right vector at `μ` (it does not pass the row's own weight
check), and the row's right vector is NOT a left vector at `μ`. -/
theorem left_right_differ :
    (authorV.all fun s => decide (q * (2 * authorV.wt (stepG c s 0) + authorV.wt (stepG c s 1)
        + authorV.wt (stepG c s (-1))) ≤ p * authorV.wt s)) = false
      ∧ leftOKT predQ live p q = false := by decide +kernel

end CoincidenceCount.RowQ
