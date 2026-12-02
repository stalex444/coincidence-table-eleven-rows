module
public import CoincidenceCount.Gen.Fires
public import CoincidenceCount.Gen.SmallDeg

@[expose] public section
/-!
# CoincidenceCount.Rows.Pisot4

Generated (row 4) by a script from the author's coincidence-graph builder (neither is in this repository) for the
general layer CoincidenceCount/Gen/Fires.lean, CoincidenceCount/Gen/SmallDeg.lean.  The script is not trusted: the kernel
re-checks everything (`fires_ok`, `hN`, the root lemmas, the counts).

f = X ^ 3 - X ^ 2 - 1   (degree 3; coefficient tuple c = (c₀, …) = (-1, 0, -1)).   THE TEST FIRES.
Builder: raw 51 states, trimmed 49, 97 edges.  Here: the 49 trimmed states with a weight `u` (a RIGHT
vector: `θ·u(s) ≤ 2u(s₀) + u(s₁) + u(s₋₁)`, successors outside the list counting 0) and with their depth
to `0` (largest depth 7).  States are written with four coordinates; the unused ones are 0.
No trap, no archimedean test: the lower direction needs neither.
-/

open Polynomial

namespace CoincidenceCount.Pisot4

/-- The coefficients of `f` below the leading one, constant term first. -/
def c : ℤ × ℤ × ℤ := (-1, 0, -1)

theorem f_eq : (X ^ 3 - X ^ 2 - 1 : ℤ[X]) = cubic c := by
  show (X ^ 3 - X ^ 2 - 1 : ℤ[X]) = X ^ 3 + C (-1 : ℤ) * X ^ 2 + C (0 : ℤ) * X + C (-1 : ℤ)
  simp only [map_neg, map_one, map_zero]
  ring

/-- `θ = thNum/thDen ≈ 2.7302332522`: the lower constant of the weight vector, rounded down. -/
def thNum : ℕ := 27302332522
def thDen : ℕ := 10000000000

/-- The largest weight (it is the weight of the state `0`). -/
def uMax : ℕ := 1000000000000000000000000000000

/-- The largest depth to `0`. -/
def depthMax : ℕ := 7

/-- `betaNum/betaDen ≈ 1.4655712318`: a rational lower bound of the positive root `β`. -/
def betaNum : ℕ := 14655712318
def betaDen : ℕ := 10000000000

/-- The number of steps after the delay `depthMax`; the explicit `n` is `depthMax + nSteps = 20816`. -/
def nSteps : ℕ := 20809

section Data
local notation "L" => STree.leaf
local notation "N" => STree.node

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- The 49 trimmed states (the builder's), as a search tree, each with its weight `u` (the exact integer
power iterate `A^150 𝟙`, rounded down to scale 10^30). -/
def ut : STree :=
  (N (N (N (N (N (N L (-3, 1, 0, 0) 71093142515535816024653444377 L) (-2, -1, 1, 0)
  157000166450733860169989459360 (N L (-2, -1, 2, 0) 504619294739466083036452050024 L)) (-2, 0, 0, 0)
  1698466758544166014912960459 (N (N L (-2, 0, 1, 0) 974910109220881869690112139569 L) (-2, 1, 0, 0)
  754926181639427105312173061196 L)) (-2, 1, 1, 0) 49437211801903255812765485760 (N (N (N L (-2, 2, -1, 0)
  213184595198959349305884715520 L) (-2, 2, 0, 0) 419372654213394185965708647334 L) (-1, -2, 1, 0)
  18107321695166414912617074149 (N (N L (-1, -2, 2, 0) 875034926507710682531278073600 L) (-1, -1, 1, 0)
  903039649671472486506444703520 L))) (-1, -1, 2, 0) 12660666092168321716754952830 (N (N (N (N L
  (-1, 0, 0, 0) 365116626140796696235611208205 L) (-1, 0, 1, 0) 257665225581665107585318414496 L)
  (-1, 1, -1, 0) 34566571560872008647957151494 (N (N L (-1, 1, 0, 0) 808103947464741966679623976555 L)
  (-1, 2, -1, 0) 951359187842657737132666565957 L)) (-1, 2, 0, 0) 4637210422072214181061745077 (N (N (N L
  (-1, 3, -1, 0) 194100861705110170689852989251 L) (0, -2, 1, 0) 545829027296056914830654514538 L)
  (0, -2, 2, 0) 134975119561644298092690889758 (N (N L (0, -1, 0, 0) 94374803092864018278609408884 L)
  (0, -1, 1, 0) 634353023717955925955083321211 L)))) (0, 0, 0, 0) 1000000000000000000000000000000 (N (N (N (N
  (N L (0, 1, -1, 0) 634353023717955925955083321211 L) (0, 1, 0, 0) 94374803092864018278609408884 (N L
  (0, 2, -2, 0) 134975119561644298092690889758 L)) (0, 2, -1, 0) 545829027296056914830654514538 (N (N L
  (1, -3, 1, 0) 194100861705110170689852989251 L) (1, -2, 0, 0) 4637210422072214181061745077 L))
  (1, -2, 1, 0) 951359187842657737132666565957 (N (N (N L (1, -1, 0, 0) 808103947464741966679623976555 L)
  (1, -1, 1, 0) 34566571560872008647957151494 L) (1, 0, -1, 0) 257665225581665107585318414496 (N (N L
  (1, 0, 0, 0) 365116626140796696235611208205 L) (1, 1, -2, 0) 12660666092168321716754952830 L)))
  (1, 1, -1, 0) 903039649671472486506444703520 (N (N (N (N L (1, 2, -2, 0) 875034926507710682531278073600 L)
  (1, 2, -1, 0) 18107321695166414912617074149 L) (2, -2, 0, 0) 419372654213394185965708647334 (N (N L
  (2, -2, 1, 0) 213184595198959349305884715520 L) (2, -1, -1, 0) 49437211801903255812765485760 L))
  (2, -1, 0, 0) 754926181639427105312173061196 (N (N (N L (2, 0, -1, 0) 974910109220881869690112139569 L)
  (2, 0, 0, 0) 1698466758544166014912960459 L) (2, 1, -2, 0) 504619294739466083036452050024 (N (N L
  (2, 1, -1, 0) 157000166450733860169989459360 L) (3, -1, 0, 0) 71093142515535816024653444377 L)))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- The same states, each with its depth to `0` (the least number of steps `h ↦ X·h + d` leading to `0`
inside the list). -/
def dt : STree :=
  (N (N (N (N (N (N L (-3, 1, 0, 0) 5 L) (-2, -1, 1, 0) 5 (N L (-2, -1, 2, 0) 3 L)) (-2, 0, 0, 0) 7 (N (N L
  (-2, 0, 1, 0) 3 L) (-2, 1, 0, 0) 3 L)) (-2, 1, 1, 0) 5 (N (N (N L (-2, 2, -1, 0) 4 L) (-2, 2, 0, 0) 4 L)
  (-1, -2, 1, 0) 6 (N (N L (-1, -2, 2, 0) 3 L) (-1, -1, 1, 0) 3 L))) (-1, -1, 2, 0) 5 (N (N (N (N L
  (-1, 0, 0, 0) 3 L) (-1, 0, 1, 0) 2 L) (-1, 1, -1, 0) 4 (N (N L (-1, 1, 0, 0) 2 L) (-1, 2, -1, 0) 2 L))
  (-1, 2, 0, 0) 6 (N (N (N L (-1, 3, -1, 0) 4 L) (0, -2, 1, 0) 3 L) (0, -2, 2, 0) 4 (N (N L (0, -1, 0, 0) 3
  L) (0, -1, 1, 0) 1 L)))) (0, 0, 0, 0) 0 (N (N (N (N (N L (0, 1, -1, 0) 1 L) (0, 1, 0, 0) 3 (N L
  (0, 2, -2, 0) 4 L)) (0, 2, -1, 0) 3 (N (N L (1, -3, 1, 0) 4 L) (1, -2, 0, 0) 6 L)) (1, -2, 1, 0) 2 (N (N (N
  L (1, -1, 0, 0) 2 L) (1, -1, 1, 0) 4 L) (1, 0, -1, 0) 2 (N (N L (1, 0, 0, 0) 3 L) (1, 1, -2, 0) 5 L)))
  (1, 1, -1, 0) 3 (N (N (N (N L (1, 2, -2, 0) 3 L) (1, 2, -1, 0) 6 L) (2, -2, 0, 0) 4 (N (N L (2, -2, 1, 0) 4
  L) (2, -1, -1, 0) 5 L)) (2, -1, 0, 0) 3 (N (N (N L (2, 0, -1, 0) 3 L) (2, 0, 0, 0) 7 L) (2, 1, -2, 0) 3 (N
  (N L (2, 1, -1, 0) 5 L) (3, -1, 0, 0) 5 L)))))

end Data

/-- The lower certificate, ONE kernel evaluation (`firesOKT`, CoincidenceCount/Gen/Fires.lean): the depth tree is
correct (every state is `0` or has a successor one level down), no depth exceeds `depthMax`, every
weighted state has a depth and a weight `≤ uMax`, and
`thNum·u(s) ≤ thDen·(2u(s₀) + u(s₁) + u(s₋₁))` at every listed state. -/
theorem fires_ok : firesOKT (step3 c) ut dt thNum thDen uMax depthMax = true := by decide +kernel

theorem u0_eq : ut.wt 0 = uMax := by decide +kernel

theorem consts_pos : 0 < uMax ∧ 0 < betaNum ∧ 0 < thDen := by decide +kernel

/-- THE LOWER BOUND, finite form: `θⁿ·u(0) ≤ uMax·Z_(D+n)(f)` for every `n`, written in `ℕ`. -/
theorem Zn_lower (n : ℕ) :
    thNum ^ n * ut.wt 0 ≤ thDen ^ n * (uMax * ZnOf (X ^ 3 - X ^ 2 - 1 : ℤ[X]) (depthMax + n)) := by
  rw [f_eq]
  exact ZnOf_cubic_lower c ut dt thNum thDen uMax depthMax fires_ok n

/-- The same with the weights cancelled (`u(0) = uMax`): `θⁿ ≤ Z_(7+n)(f)`, in `ℕ`. -/
theorem theta_pow_le (n : ℕ) : thNum ^ n ≤ thDen ^ n * ZnOf (X ^ 3 - X ^ 2 - 1 : ℤ[X]) (depthMax + n) := by
  have h := Zn_lower n
  rw [u0_eq] at h
  have h' : thNum ^ n * uMax ≤ (thDen ^ n * ZnOf (X ^ 3 - X ^ 2 - 1 : ℤ[X]) (depthMax + n)) * uMax :=
    le_of_le_of_eq h (by ring)
  exact Nat.le_of_mul_le_mul_right h' consts_pos.1

/-! ### Which root: the positive root is unique, and bracketed, in ANY linearly ordered field -/

section
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- `(y − x)·S(x, y) = x^3·f(y) − y^3·f(x)`, with `S` a sum of monomials with coefficient `+1`
(`f = X^3 − g`, `g` with coefficients in `{0, 1}`: one sign change). -/
theorem key_id (x y : K) :
    (y - x) * (y ^ 2 + x * y + x ^ 2 + x ^ 2 * y ^ 2) = x ^ 3 * (y ^ 3 - y ^ 2 - 1) - y ^ 3 * (x ^ 3 - x ^ 2 - 1) := by
  ring

/-- Two positive roots of `f` are equal. -/
theorem pos_root_unique (x y : K) (hx : 0 < x) (hy : 0 < y)
    (fx : x ^ 3 - x ^ 2 - 1 = 0) (fy : y ^ 3 - y ^ 2 - 1 = 0) : x = y := by
  have hS : 0 < y ^ 2 + x * y + x ^ 2 + x ^ 2 * y ^ 2 := by positivity
  have key : (y - x) * (y ^ 2 + x * y + x ^ 2 + x ^ 2 * y ^ 2) = 0 := by
    linear_combination x ^ 3 * fy - y ^ 3 * fx
  rcases mul_eq_zero.mp key with h | h
  · linarith
  · linarith

/-- Every positive root is at least `14655712318/10000000000` (`f` is negative there). -/
theorem root_ge (β : K) (hβ : 0 < β) (hroot : β ^ 3 - β ^ 2 - 1 = 0) : (14655712318 : K) ≤ 10000000000 * β := by
  by_contra hcon
  have hlt : (10000000000 : K) * β < 14655712318 := not_le.mp hcon
  obtain ⟨p, hp⟩ : ∃ p : K, p = 14655712318 / 10000000000 := ⟨_, rfl⟩
  have hpβ : β < p := by
    rw [hp, lt_div_iff₀ (by norm_num)]
    linarith
  have hp0 : 0 < p := lt_trans hβ hpβ
  have hS : 0 < p ^ 2 + β * p + β ^ 2 + β ^ 2 * p ^ 2 := by positivity
  have hF : p ^ 3 - p ^ 2 - 1 < 0 := by
    rw [hp]
    norm_num
  have key : (p - β) * (p ^ 2 + β * p + β ^ 2 + β ^ 2 * p ^ 2) = β ^ 3 * (p ^ 3 - p ^ 2 - 1) := by
    linear_combination (-(p ^ 3)) * hroot
  have h1 : 0 < (p - β) * (p ^ 2 + β * p + β ^ 2 + β ^ 2 * p ^ 2) := mul_pos (sub_pos.2 hpβ) hS
  have h2 : β ^ 3 * (p ^ 3 - p ^ 2 - 1) < 0 := mul_neg_of_pos_of_neg (pow_pos hβ 3) hF
  linarith

/-- Every positive root is at most `14655712319/10000000000` (`f` is positive there). -/
theorem root_le (β : K) (hβ : 0 < β) (hroot : β ^ 3 - β ^ 2 - 1 = 0) : 10000000000 * β ≤ (14655712319 : K) := by
  by_contra hcon
  have hlt : (14655712319 : K) < 10000000000 * β := not_le.mp hcon
  obtain ⟨p, hp⟩ : ∃ p : K, p = 14655712319 / 10000000000 := ⟨_, rfl⟩
  have hpβ : p < β := by
    rw [hp, div_lt_iff₀ (by norm_num)]
    linarith
  have hp0 : 0 < p := by
    rw [hp]
    norm_num
  have hS : 0 < β ^ 2 + p * β + p ^ 2 + p ^ 2 * β ^ 2 := by positivity
  have hF : 0 < p ^ 3 - p ^ 2 - 1 := by
    rw [hp]
    norm_num
  have key : (β - p) * (β ^ 2 + p * β + p ^ 2 + p ^ 2 * β ^ 2) = -(β ^ 3 * (p ^ 3 - p ^ 2 - 1)) := by
    linear_combination (p ^ 3) * hroot
  have h1 : 0 < (β - p) * (β ^ 2 + p * β + p ^ 2 + p ^ 2 * β ^ 2) := mul_pos (sub_pos.2 hpβ) hS
  have h2 : 0 < β ^ 3 * (p ^ 3 - p ^ 2 - 1) := mul_pos (pow_pos hβ 3) hF
  linarith

/-- The bracket of the positive root, in any linearly ordered field (no completeness used). -/
theorem pos_root_bracket (β : K) (hβ : 0 < β) (hroot : β ^ 3 - β ^ 2 - 1 = 0) :
    (14655712318 : K) ≤ 10000000000 * β ∧ 10000000000 * β ≤ (14655712319 : K) :=
  ⟨root_ge β hβ hroot, root_le β hβ hroot⟩

theorem root_ge_cast (β : K) (hβ : 0 < β) (hroot : β ^ 3 - β ^ 2 - 1 = 0) :
    ((betaNum : ℕ) : K) ≤ ((betaDen : ℕ) : K) * β := by
  show ((14655712318 : ℕ) : K) ≤ ((10000000000 : ℕ) : K) * β
  push_cast
  exact root_ge β hβ hroot

end

/-! ### The row -/

/-- The one inequality between explicit naturals, by the kernel: with `θ = thNum/thDen`, `P/Qd = betaNum/betaDen`,
`(4·Qd)^(D+N)·(thDen^N·uMax) < thNum^N·u(0)·P^(D+N)`, i.e. `(4·Qd/P)^(D+N) < θ^N·u(0)/uMax`, at `N = 20809`. -/
theorem hN : (4 * betaDen) ^ (depthMax + nSteps) * (thDen ^ nSteps * uMax)
    < thNum ^ nSteps * ut.wt 0 * betaNum ^ (depthMax + nSteps) := by decide +kernel

theorem n0_eq : depthMax + nSteps = 20816 := by decide +kernel

/-- THE ROW, at an explicit `n`.  For every positive root `β` of `f = X ^ 3 - X ^ 2 - 1` in a linearly ordered field,
`(4/β)^n < Zₙ(f)` at `n = 20816`.  `N = 20809` is the least `N` for which the inequality `hN` holds with these constants (Python); it is NOT claimed to be the least `n` at which the test fires. -/
theorem fires_at {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (β : K) (hβ : 0 < β) (hroot : β ^ 3 - β ^ 2 - 1 = 0) :
    (4 / β) ^ 20816 < ((ZnOf (X ^ 3 - X ^ 2 - 1 : ℤ[X]) 20816 : ℕ) : K) := by
  have h := ZnOf_fires_at (X ^ 3 - X ^ 2 - 1 : ℤ[X]) thNum thDen uMax (ut.wt 0) depthMax betaNum betaDen nSteps
    Zn_lower consts_pos.2.1 hN β hβ (root_ge_cast β hβ hroot)
  rwa [n0_eq] at h

/-- THE ROW.  For every positive root `β` of `f = X ^ 3 - X ^ 2 - 1` in a linearly ordered field, THE TEST FIRES:
there is `n ≥ 1` with `(4/β)ⁿ < Zₙ(f)`. -/
theorem fires {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (β : K) (hβ : 0 < β) (hroot : β ^ 3 - β ^ 2 - 1 = 0) :
    ∃ n : ℕ, 1 ≤ n ∧ (4 / β) ^ n < ((ZnOf (X ^ 3 - X ^ 2 - 1 : ℤ[X]) n : ℕ) : K) :=
  ⟨20816, by norm_num, fires_at β hβ hroot⟩

/-- The same with `ZnOf` written out: the statement does not depend on where the definition lives. -/
theorem fires_unfolded {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (β : K) (hβ : 0 < β) (hroot : β ^ 3 - β ^ 2 - 1 = 0) :
    ∃ n : ℕ, 1 ≤ n ∧ (4 / β) ^ n
      < ((Nat.card {w : (Fin n → Fin 2) × (Fin n → Fin 2) //
          (X ^ 3 - X ^ 2 - 1 : ℤ[X]) ∣
            ∑ k : Fin n, C (((w.1 k : ℕ) : ℤ) - ((w.2 k : ℕ) : ℤ)) * X ^ (k : ℕ)} : ℕ) : K) :=
  fires β hβ hroot

/-! ### The hypotheses are not empty -/

/-- A positive real root exists, in the stated bracket (intermediate value theorem). -/
theorem exists_pos_root : ∃ β : ℝ, (14655712318 : ℝ) ≤ 10000000000 * β ∧ 10000000000 * β ≤ 14655712319
    ∧ β ^ 3 - β ^ 2 - 1 = 0 := by
  have hcont : ContinuousOn (fun x : ℝ => x ^ 3 - x ^ 2 - 1)
      (Set.Icc (14655712318 / 10000000000) (14655712319 / 10000000000)) := by fun_prop
  have h := intermediate_value_Icc
    (show (14655712318 / 10000000000 : ℝ) ≤ 14655712319 / 10000000000 by norm_num) hcont
  have hmem : (0 : ℝ) ∈ Set.Icc
      ((fun x : ℝ => x ^ 3 - x ^ 2 - 1) (14655712318 / 10000000000))
      ((fun x : ℝ => x ^ 3 - x ^ 2 - 1) (14655712319 / 10000000000)) := by
    refine ⟨?_, ?_⟩ <;> norm_num
  obtain ⟨s, hs, hs0⟩ := h hmem
  have hl := hs.1
  have hh := hs.2
  exact ⟨s, by linarith, by linarith, hs0⟩

theorem fires_real_instance : ∃ β : ℝ, 0 < β ∧ β ^ 3 - β ^ 2 - 1 = 0 ∧
    ∃ n : ℕ, 1 ≤ n ∧ (4 / β) ^ n < ((ZnOf (X ^ 3 - X ^ 2 - 1 : ℤ[X]) n : ℕ) : ℝ) := by
  obtain ⟨β, h1, -, h3⟩ := exists_pos_root
  have hβ : (0 : ℝ) < β := by linarith
  exact ⟨β, hβ, h3, fires β hβ h3⟩

/-! ### The definition check: the first values of `Zₙ(f)` from the definition alone -/

/-- The 256 pairs of words of length 4, counted by the kernel. -/
theorem count_four :
    Fintype.card {w : (Fin 4 → Fin 2) × (Fin 4 → Fin 2) // ∀ j : Fin 3, rho4C c w j = 0} = 20 := by
  decide +kernel

/-- From the definition alone (no graph, no certificate): `Zₙ = 2ⁿ` for `n ≤ 3` (true for every monic
polynomial of degree 3) and `Z_4 = 20` (the first value that depends on the coefficients). -/
theorem Zn_small : ZnOf (X ^ 3 - X ^ 2 - 1 : ℤ[X]) 1 = 2 ∧ ZnOf (X ^ 3 - X ^ 2 - 1 : ℤ[X]) 2 = 4 ∧ ZnOf (X ^ 3 - X ^ 2 - 1 : ℤ[X]) 3 = 8
    ∧ ZnOf (X ^ 3 - X ^ 2 - 1 : ℤ[X]) 4 = 20 := by
  rw [f_eq]
  refine ⟨ZnOf_cubic_of_le_three c 1 (by norm_num), ZnOf_cubic_of_le_three c 2 (by norm_num), ZnOf_cubic_of_le_three c 3 (by norm_num), ?_⟩
  rw [ZnOf_cubic_four]
  exact count_four

/-! ### Controls -/

/-- Control: the conclusion is not automatic.  At `n = 1` the test does NOT fire: `Z₁ = 2 ≤ 4/β`. -/
theorem not_at_one {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (β : K) (hβ : 0 < β) (hroot : β ^ 3 - β ^ 2 - 1 = 0) :
    ¬ (4 / β) ^ 1 < ((ZnOf (X ^ 3 - X ^ 2 - 1 : ℤ[X]) 1 : ℕ) : K) := by
  have h1 : ((ZnOf (X ^ 3 - X ^ 2 - 1 : ℤ[X]) 1 : ℕ) : K) = 2 := by
    rw [Zn_small.1]
    norm_num
  have h2 := root_le β hβ hroot
  rw [pow_one, h1, not_lt, le_div_iff₀ hβ]
  linarith

/-- Sizes: 49 states in each tree, and 97 (state, digit) pairs whose successor is again a listed state
(the builder's edge count). -/
theorem sizes : ut.size = 49 ∧ dt.size = 49
    ∧ (ut.keys.map fun s =>
        (([0, 1, -1] : List ℤ).filter fun d => ut.has (step3 c s d)).length).sum = 97 := by
  decide +kernel

/-- Control: with `thNum` raised by one unit (to `27302332523`) the certificate is REJECTED, so the weight
inequality is really checked and `θ` cannot be raised at this vector. -/
theorem cert_fails_above : firesOKT (step3 c) ut dt 27302332523 thDen uMax depthMax = false := by
  decide +kernel

/-- Control: without the depth tree the certificate is REJECTED (reachability is really used). -/
theorem cert_fails_without_depth :
    firesOKT (step3 c) ut STree.leaf thNum thDen uMax depthMax = false := by decide +kernel

end CoincidenceCount.Pisot4
