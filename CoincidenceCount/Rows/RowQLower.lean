module
public import CoincidenceCount.Gen.Lower
public import CoincidenceCount.Rows.RowQWitness
public import CoincidenceCount.Rows.RowQDepthData

@[expose] public section
/-!
# CoincidenceCount.Rows.RowQLower

THE LOWER SIDE of the witness of the author's certificate for f = X⁴ − X − 1, in finite form.
The author's certificate places the growth rate `lim Zₙ^(1/n)` in `[θ, μ]`, the lower end by strong
connectivity of the graph.  No limit is formalized here.  What is proved is the finite inequality behind it:
  * `reach_ok` (kernel): every one of the 1253 states is reachable from `0` in at most 22 steps
    (the depth tree of CoincidenceCount/Rows/RowQDepthData.lean passes `reachOKT`);
  * `Zn_lower`:  `θⁿ · v(0) ≤ (∑ᵢ v(i)) · Zₙ₊₂₂(f)`  for every `n`, written in `ℕ` as
    `thNumⁿ · v(0) ≤ thDenⁿ · (wtot authorV · Zₙ₊₂₂)`, with `θ = thNum/thDen` and `v` those of the author's
    certificate;
  * `Zn_two_sided`: that and `qⁿ · Zₙ ≤ pⁿ` together.
  * `Zn_lower_explicit`: `θⁿ ≤ 1253 · Zₙ₊₂₂(f)` (in `ℕ`: `thNumⁿ ≤ thDenⁿ · (1253 · Zₙ₊₂₂)`), because `v(0)` is
    the largest of the 1253 entries of `v` (`author_v_max`, kernel).
  * `Zn_le_mu_pow`, `theta_pow_le`: the two bounds in any linearly ordered field,
    `Zₙ ≤ μⁿ` and `θⁿ ≤ 1253 · Zₙ₊₂₂`.
So `Zₙ(f)` grows at least like `θⁿ` and at most like `μⁿ`, `μ − θ < 10⁻¹⁷²` (`width_lt`).  NOT proved: any
statement about a limit or about entropy.  Nothing here is compared.
-/

open Polynomial

namespace CoincidenceCount.RowQ

/-- The depth tree, one kernel evaluation: it has every state of `authorV`, every state is `0` or has
a predecessor one level up, and no depth exceeds `depthMax = 22`. -/
theorem reach_ok : reachOKT predQ depthT = true
    ∧ (depthT.all fun i => decide (depthT.wt i ≤ depthMax)) = true
    ∧ (authorV.all fun s => depthT.has s) = true ∧ depthT.size = 1253 ∧ depthMax = 22 := by
  decide +kernel

/-- `∑ᵢ v(i)·Wₙ(i) ≤ (∑ᵢ v(i)) · Zₙ₊₂₂(f)`. -/
theorem wsum_le (n : ℕ) :
    wsum c authorV n ≤ wtot authorV * ZnOf (X ^ 4 - X - 1 : ℤ[X]) (n + 22) := by
  obtain ⟨hreach, hK, hsub, -, hmax⟩ := reach_ok
  rw [f_eq, ZnOf_quartic_eq_fullWalksG, ← hmax]
  exact wsum_le_of_reach c predQ step_predQ depthT hreach depthMax hK authorV hsub n

/-- THE LOWER BOUND, finite form: `θⁿ · v(0) ≤ (∑ᵢ v(i)) · Zₙ₊₂₂(f)` for every `n`, with the
`θ = thNum/thDen` and the vector `v` of the author's certificate. -/
theorem Zn_lower (n : ℕ) :
    thNum ^ n * authorV.wt 0
      ≤ thDen ^ n * (wtot authorV * ZnOf (X ^ 4 - X - 1 : ℤ[X]) (n + 22)) :=
  le_trans (author_sandwich n).1 (Nat.mul_le_mul_left _ (wsum_le n))

/-- Both sides, with the constants of the author's certificate: `θⁿ·v(0) ≤ (∑v)·Zₙ₊₂₂` and `Zₙ ≤ μⁿ`. -/
theorem Zn_two_sided (n : ℕ) :
    thNum ^ n * authorV.wt 0
        ≤ thDen ^ n * (wtot authorV * ZnOf (X ^ 4 - X - 1 : ℤ[X]) (n + 22))
      ∧ q ^ n * ZnOf (X ^ 4 - X - 1 : ℤ[X]) n ≤ p ^ n :=
  ⟨Zn_lower n, Zn_le_by_author_witness n⟩

/-- The constants are positive: `v(0) > 0`, `thNum > 0`, `thDen > 0`, and `θ < μ`. -/
theorem lower_constants_pos : 0 < authorV.wt 0 ∧ 0 < thNum ∧ 0 < thDen ∧ thNum * q < p * thDen := by
  decide +kernel

/-- Kernel: `v(0)` is the largest entry of the vector of the author's certificate, and the tree has 1253 states. -/
theorem author_v_max :
    (authorV.all fun s => decide (authorV.wt s ≤ authorV.wt 0)) = true ∧ authorV.size = 1253 := by
  decide +kernel

/-- THE LOWER BOUND with explicit constants: `θⁿ ≤ 1253 · Zₙ₊₂₂(f)` for every `n`, written in `ℕ`.
(1253 is the number of states: `∑ᵢ v(i) ≤ 1253 · v(0)` because `v(0)` is the largest entry.) -/
theorem Zn_lower_explicit (n : ℕ) :
    thNum ^ n ≤ thDen ^ n * (1253 * ZnOf (X ^ 4 - X - 1 : ℤ[X]) (n + 22)) := by
  obtain ⟨hmax, hsize⟩ := author_v_max
  have h1 := Zn_lower n
  have h2 : wtot authorV ≤ 1253 * authorV.wt 0 := by
    have h := wtot_le authorV (authorV.wt 0) hmax
    rwa [hsize] at h
  have hpos := lower_constants_pos.1
  have h3 : thNum ^ n * authorV.wt 0
      ≤ (thDen ^ n * (1253 * ZnOf (X ^ 4 - X - 1 : ℤ[X]) (n + 22))) * authorV.wt 0 := by
    calc thNum ^ n * authorV.wt 0
        ≤ thDen ^ n * (wtot authorV * ZnOf (X ^ 4 - X - 1 : ℤ[X]) (n + 22)) := h1
      _ ≤ thDen ^ n * ((1253 * authorV.wt 0) * ZnOf (X ^ 4 - X - 1 : ℤ[X]) (n + 22)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2)
      _ = (thDen ^ n * (1253 * ZnOf (X ^ 4 - X - 1 : ℤ[X]) (n + 22))) * authorV.wt 0 := by ring
  exact Nat.le_of_mul_le_mul_right h3 hpos

/-! ### The two bounds in a linearly ordered field, with `μ = p/q` and `θ = thNum/thDen` -/

/-- `Zₙ(f) ≤ μⁿ`. -/
theorem Zn_le_mu_pow {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (n : ℕ) :
    ((ZnOf (X ^ 4 - X - 1 : ℤ[X]) n : ℕ) : K) ≤ ((p : K) / (q : K)) ^ n := by
  have h1 := Zn_le n
  have hqK : (0 : K) < (q : K) := by exact_mod_cast q_pos
  have h2 : (q : K) ^ n * ((ZnOf (X ^ 4 - X - 1 : ℤ[X]) n : ℕ) : K) ≤ (p : K) ^ n := by
    exact_mod_cast h1
  rw [div_pow, le_div_iff₀ (pow_pos hqK n)]
  exact le_of_eq_of_le (by ring) h2

/-- `θⁿ ≤ 1253 · Zₙ₊₂₂(f)`. -/
theorem theta_pow_le {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (n : ℕ) :
    ((thNum : K) / (thDen : K)) ^ n
      ≤ 1253 * ((ZnOf (X ^ 4 - X - 1 : ℤ[X]) (n + 22) : ℕ) : K) := by
  have h1 := Zn_lower_explicit n
  have hdK : (0 : K) < (thDen : K) := by exact_mod_cast lower_constants_pos.2.2.1
  have h2 : (thNum : K) ^ n
      ≤ (thDen : K) ^ n * (1253 * ((ZnOf (X ^ 4 - X - 1 : ℤ[X]) (n + 22) : ℕ) : K)) := by
    exact_mod_cast h1
  rw [div_pow, div_le_iff₀ (pow_pos hdK n)]
  exact le_of_le_of_eq h2 (by ring)

/-- The interval of the author's certificate is narrow: `0 < μ − θ < 10⁻¹⁷²` (cross-multiplied, in `ℕ`). -/
theorem width_lt : thNum * q < p * thDen
    ∧ p * thDen * 10 ^ 172 < thNum * q * 10 ^ 172 + q * thDen := by decide +kernel

/-- Control: at the lower constant `θ` of the author's certificate the row's own weight inequality (the right vector of
`live`) FAILS, so `row_ok` really checks it, and `μ` cannot be replaced by `θ`. -/
theorem right_fails_at_theta :
    (live.all fun s => decide (thDen * (2 * live.wt (stepG c s 0) + live.wt (stepG c s 1)
        + live.wt (stepG c s (-1))) ≤ thNum * live.wt s)) = false := by decide +kernel

end CoincidenceCount.RowQ
