module
public import CoincidenceCount.Gen.Fires

@[expose] public section
/-!
# CoincidenceCount.Gen.Levels

A SHARPER CONSTANT FOR THE LOWER BOUND: LEVEL TREES.
CoincidenceCount/Gen/Fires.lean starts its induction from `u(s) ≤ U·walksA step D s` (every listed state reaches `0`
within `D` steps: one walk), which loses a factor of about `ρ^D`.  Here the induction starts from certified
lower bounds of the walk counts themselves:
  * a level tree `t` at level `k` carries numbers `t.wt s ≤ walksA step k s` (`0` off the tree);
  * `lvl0OK`, `lvl0_bound`: level `0` (only the state `0`, with value `≤ 1`);
  * `lvlStepOK`, `lvlStep_bound`: from level `k` to level `k + 1`, one Boolean check per state,
    `t.wt s ≤ 2·prev.wt(s₀) + prev.wt(s₁) + prev.wt(s₋₁)`.  A row proves one small theorem per level, so the
    kernel never holds more than one level at a time;
  * `levelBaseOKT`, `walksA_weighted_lower_base`, `ZnOf_lower_of_level`: with `G·u(s) ≤ H·(level K)(s)` at
    every listed state and the same right-vector inequality as in `firesOKT`,
    `aⁿ·(G·u(0)) ≤ bⁿ·(H·ZnOf f (K + n))`, for ANY `f`.  No depth tree and no loop at `0` is needed here.
  * `ZnOf_ge_of_level`: `(level k)(0) ≤ ZnOf f k`.
-/

open Polynomial

namespace CoincidenceCount

/-- Level `0`: only the state `0` may carry a value, and it is at most `1`. -/
def lvl0OK (t : STree) : Bool := t.all fun s => decide (s = 0) && decide (t.wt s ≤ 1)

/-- One level up: every value is at most the weighted sum of the previous level over the three successors. -/
def lvlStepOK (step : St → ℤ → St) (prev t : STree) : Bool :=
  t.all fun s =>
    decide (t.wt s ≤ 2 * prev.wt (step s 0) + prev.wt (step s 1) + prev.wt (step s (-1)))

theorem lvl0_bound (step : St → ℤ → St) (t : STree) (h : lvl0OK t = true) :
    ∀ s : St, t.wt s ≤ walksA step 0 s := by
  intro s
  by_cases hm : STree.Mem s t
  · have h1 := STree.all_of_mem _ t h s hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨hs, hw⟩ := h1
    subst hs
    rw [walksA_zero, ite_eq_left rfl]
    exact hw
  · rw [STree.wt_eq_zero_of_not_mem t s hm]
    exact Nat.zero_le _

theorem lvlStep_bound (step : St → ℤ → St) (prev t : STree) (k : ℕ)
    (hprev : ∀ s : St, prev.wt s ≤ walksA step k s) (h : lvlStepOK step prev t = true) :
    ∀ s : St, t.wt s ≤ walksA step (k + 1) s := by
  intro s
  by_cases hm : STree.Mem s t
  · have h1 := STree.all_of_mem _ t h s hm
    simp only [decide_eq_true_eq] at h1
    rw [walksA_succ]
    exact le_trans h1
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 (hprev _)) (hprev _)) (hprev _))
  · rw [STree.wt_eq_zero_of_not_mem t s hm]
    exact Nat.zero_le _

/-- The weighted lower bound from an ARBITRARY base inequality `G·u(s) ≤ H·walksA step Kd s`. -/
theorem walksA_weighted_lower_base (step : St → ℤ → St) (ut : STree) (a b G H Kd : ℕ)
    (hbase : ∀ s : St, G * ut.wt s ≤ H * walksA step Kd s)
    (hu : (ut.all fun s => decide (a * ut.wt s
        ≤ b * (2 * ut.wt (step s 0) + ut.wt (step s 1) + ut.wt (step s (-1))))) = true) :
    ∀ (n : ℕ) (s : St), a ^ n * (G * ut.wt s) ≤ b ^ n * (H * walksA step (Kd + n) s) := by
  have hu' := STree.all_of_mem _ ut hu
  intro n
  induction n with
  | zero =>
    intro s
    simp only [pow_zero, one_mul, Nat.add_zero]
    exact hbase s
  | succ n ih =>
    intro s
    by_cases hm : STree.Mem s ut
    · have hineq := hu' s hm
      simp only [decide_eq_true_eq] at hineq
      have i0 := ih (step s 0)
      have i1 := ih (step s 1)
      have i2 := ih (step s (-1))
      show a ^ (n + 1) * (G * ut.wt s) ≤ b ^ (n + 1) * (H * walksA step (Kd + n + 1) s)
      rw [walksA_succ]
      calc a ^ (n + 1) * (G * ut.wt s) = a ^ n * (G * (a * ut.wt s)) := by ring
        _ ≤ a ^ n * (G * (b * (2 * ut.wt (step s 0) + ut.wt (step s 1) + ut.wt (step s (-1))))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hineq)
        _ = b * (2 * (a ^ n * (G * ut.wt (step s 0))) + a ^ n * (G * ut.wt (step s 1))
              + a ^ n * (G * ut.wt (step s (-1)))) := by ring
        _ ≤ b * (2 * (b ^ n * (H * walksA step (Kd + n) (step s 0)))
              + b ^ n * (H * walksA step (Kd + n) (step s 1))
              + b ^ n * (H * walksA step (Kd + n) (step s (-1)))) :=
            Nat.mul_le_mul_left _
              (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 i0) i1) i2)
        _ = b ^ (n + 1) * (H * (2 * walksA step (Kd + n) (step s 0)
              + walksA step (Kd + n) (step s 1) + walksA step (Kd + n) (step s (-1)))) := by ring
    · rw [STree.wt_eq_zero_of_not_mem ut s hm]
      simp

/-- The base certificate, a `Bool`: `G·u(s) ≤ H·(level K)(s)` and the right lower inequality
`a·u(s) ≤ b·(2u(s₀) + u(s₁) + u(s₋₁))`, at every state of the weight tree `ut`. -/
def levelBaseOKT (step : St → ℤ → St) (ut lvK : STree) (a b G H : ℕ) : Bool :=
  (ut.all fun s => decide (G * ut.wt s ≤ H * lvK.wt s))
    && (ut.all fun s => decide (a * ut.wt s
          ≤ b * (2 * ut.wt (step s 0) + ut.wt (step s 1) + ut.wt (step s (-1)))))

/-- THE LOWER BOUND with a level base, for ANY `f`: `aⁿ·(G·u(0)) ≤ bⁿ·(H·ZnOf f (Kd + n))`. -/
theorem ZnOf_lower_of_level (f : ℤ[X]) (toP : St → ℤ[X]) (step : St → ℤ → St) (h0 : toP 0 = 0)
    (hspec : ∀ s d, ∃ R : ℤ[X], X * toP s + C d = toP (step s d) + f * R)
    (ut lvK : STree) (a b G H Kd : ℕ) (hlv : ∀ s : St, lvK.wt s ≤ walksA step Kd s)
    (h : levelBaseOKT step ut lvK a b G H = true) (n : ℕ) :
    a ^ n * (G * ut.wt 0) ≤ b ^ n * (H * ZnOf f (Kd + n)) := by
  simp only [levelBaseOKT, Bool.and_eq_true] at h
  obtain ⟨hb, hu⟩ := h
  have hb' := STree.all_of_mem _ ut hb
  have hbase : ∀ s : St, G * ut.wt s ≤ H * walksA step Kd s := by
    intro s
    by_cases hm : STree.Mem s ut
    · have h1 := hb' s hm
      simp only [decide_eq_true_eq] at h1
      exact le_trans h1 (Nat.mul_le_mul_left _ (hlv s))
    · rw [STree.wt_eq_zero_of_not_mem ut s hm]
      simp
  exact le_trans (walksA_weighted_lower_base step ut a b G H Kd hbase hu n 0)
    (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (walksA_zero_le_ZnOf f toP step h0 hspec (Kd + n))))

/-- A level value at the state `0` is a lower bound of `ZnOf f k`, for ANY `f`. -/
theorem ZnOf_ge_of_level (f : ℤ[X]) (toP : St → ℤ[X]) (step : St → ℤ → St) (h0 : toP 0 = 0)
    (hspec : ∀ s d, ∃ R : ℤ[X], X * toP s + C d = toP (step s d) + f * R)
    (t : STree) (k : ℕ) (hlv : ∀ s : St, t.wt s ≤ walksA step k s) : t.wt 0 ≤ ZnOf f k :=
  le_trans (hlv 0) (walksA_zero_le_ZnOf f toP step h0 hspec k)

/-! ## Degrees 2, 3, 4 -/

theorem ZnOf_quadratic_lower_level (c : ℤ × ℤ) (ut lvK : STree) (a b G H Kd : ℕ)
    (hlv : ∀ s : St, lvK.wt s ≤ walksA (step2 c) Kd s)
    (h : levelBaseOKT (step2 c) ut lvK a b G H = true) (n : ℕ) :
    a ^ n * (G * ut.wt 0) ≤ b ^ n * (H * ZnOf (quadratic c) (Kd + n)) :=
  ZnOf_lower_of_level (quadratic c) toPoly2 (step2 c) toPoly2_zero
    (fun s d => ⟨C s.2.1, step2_spec c s d⟩) ut lvK a b G H Kd hlv h n

theorem ZnOf_cubic_lower_level (c : ℤ × ℤ × ℤ) (ut lvK : STree) (a b G H Kd : ℕ)
    (hlv : ∀ s : St, lvK.wt s ≤ walksA (step3 c) Kd s)
    (h : levelBaseOKT (step3 c) ut lvK a b G H = true) (n : ℕ) :
    a ^ n * (G * ut.wt 0) ≤ b ^ n * (H * ZnOf (cubic c) (Kd + n)) :=
  ZnOf_lower_of_level (cubic c) toPoly3 (step3 c) toPoly3_zero
    (fun s d => ⟨C s.2.2.1, step3_spec c s d⟩) ut lvK a b G H Kd hlv h n

theorem ZnOf_quartic_lower_level (c : St) (ut lvK : STree) (a b G H Kd : ℕ)
    (hlv : ∀ s : St, lvK.wt s ≤ walksA (stepG c) Kd s)
    (h : levelBaseOKT (stepG c) ut lvK a b G H = true) (n : ℕ) :
    a ^ n * (G * ut.wt 0) ≤ b ^ n * (H * ZnOf (quartic c) (Kd + n)) :=
  ZnOf_lower_of_level (quartic c) toPoly (stepG c) toPoly_zero
    (fun s d => ⟨C s.2.2.2, step_specG c s d⟩) ut lvK a b G H Kd hlv h n

theorem ZnOf_quadratic_ge_of_level (c : ℤ × ℤ) (t : STree) (k : ℕ)
    (hlv : ∀ s : St, t.wt s ≤ walksA (step2 c) k s) : t.wt 0 ≤ ZnOf (quadratic c) k :=
  ZnOf_ge_of_level (quadratic c) toPoly2 (step2 c) toPoly2_zero
    (fun s d => ⟨C s.2.1, step2_spec c s d⟩) t k hlv

theorem ZnOf_cubic_ge_of_level (c : ℤ × ℤ × ℤ) (t : STree) (k : ℕ)
    (hlv : ∀ s : St, t.wt s ≤ walksA (step3 c) k s) : t.wt 0 ≤ ZnOf (cubic c) k :=
  ZnOf_ge_of_level (cubic c) toPoly3 (step3 c) toPoly3_zero
    (fun s d => ⟨C s.2.2.1, step3_spec c s d⟩) t k hlv

theorem ZnOf_quartic_ge_of_level (c : St) (t : STree) (k : ℕ)
    (hlv : ∀ s : St, t.wt s ≤ walksA (stepG c) k s) : t.wt 0 ≤ ZnOf (quartic c) k :=
  ZnOf_ge_of_level (quartic c) toPoly (stepG c) toPoly_zero
    (fun s d => ⟨C s.2.2.2, step_specG c s d⟩) t k hlv

end CoincidenceCount
