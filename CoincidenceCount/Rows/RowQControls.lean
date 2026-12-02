module
public import CoincidenceCount.Rows.RowQ

@[expose] public section
/-!
# CoincidenceCount.Rows.RowQControls

CONTROLS for the row f = X⁴ − X − 1.  Nothing here is used by `CoincidenceCount.RowQ.Zn_lt`.
The hypotheses of `Zn_lt` are needed: at `n = 0` the conclusion is false for every `β`
(`not_lt_at_zero`), and `f` has a NEGATIVE real root at which the conclusion is false at `n = 1`
(`neg_root_fails`).  So neither `1 ≤ n` nor `0 < β` can be dropped.
-/

open Polynomial

namespace CoincidenceCount.RowQ

theorem Zn_zero : ZnOf (X ^ 4 - X - 1 : ℤ[X]) 0 = 1 := by
  rw [f_eq]
  exact ZnOf_quartic_of_le_four c 0 (by norm_num)

/-- Control: at `n = 0` the conclusion of `Zn_lt` is false, whatever `β` is. -/
theorem not_lt_at_zero {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (β : K) :
    ¬ (((ZnOf (X ^ 4 - X - 1 : ℤ[X]) 0 : ℕ) : K) < (4 / β) ^ 0) := by
  rw [Zn_zero]
  simp

/-- `f` has a negative real root, in `[−0.73, −0.72]`. -/
theorem exists_neg_root : ∃ γ : ℝ, (-73 / 100 : ℝ) ≤ γ ∧ γ ≤ -72 / 100 ∧ γ ^ 4 - γ - 1 = 0 := by
  have hcont : ContinuousOn (fun x : ℝ => x ^ 4 - x - 1) (Set.Icc (-73 / 100) (-72 / 100)) := by
    fun_prop
  have h := intermediate_value_Icc' (show (-73 / 100 : ℝ) ≤ -72 / 100 by norm_num) hcont
  have hmem : (0 : ℝ) ∈ Set.Icc ((fun x : ℝ => x ^ 4 - x - 1) (-72 / 100))
      ((fun x : ℝ => x ^ 4 - x - 1) (-73 / 100)) := by
    refine ⟨?_, ?_⟩ <;> norm_num
  obtain ⟨γ, hγ, hγ0⟩ := h hmem
  exact ⟨γ, hγ.1, hγ.2, hγ0⟩

/-- Control: at the negative real root the conclusion of `Zn_lt` is false already at `n = 1`
(`Z₁ = 2`, `4/γ < 0`).  So `0 < β` cannot be dropped. -/
theorem neg_root_fails : ∃ γ : ℝ, γ ^ 4 - γ - 1 = 0
    ∧ ¬ (((ZnOf (X ^ 4 - X - 1 : ℤ[X]) 1 : ℕ) : ℝ) < (4 / γ) ^ 1) := by
  obtain ⟨γ, h1, h2, h3⟩ := exists_neg_root
  refine ⟨γ, h3, ?_⟩
  have hneg : γ < 0 := by linarith
  have h4 : 4 / γ < 0 := div_neg_of_pos_of_neg (by norm_num) hneg
  rw [Zn_small.1, pow_one]
  push_cast
  linarith

end CoincidenceCount.RowQ
