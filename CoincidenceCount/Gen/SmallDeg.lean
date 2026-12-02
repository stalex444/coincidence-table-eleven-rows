module
public import CoincidenceCount.Gen.Fires
public import CoincidenceCount.Gen.Small

@[expose] public section
/-!
# CoincidenceCount.Gen.SmallDeg

SMALL VALUES FROM THE DEFINITION, for monic polynomials of degree 2 and 3 (the quartic case is
CoincidenceCount/Gen/Small.lean, unchanged).  No graph, no step, no certificate is used: this file imports
CoincidenceCount/Gen/Fires.lean only for the two definitions `quadratic c`, `cubic c`.
  * `monic_dvd_digits_iff`: for ANY monic `f` and `n ≤ natDegree f`, `f` divides `Σₖ aₖXᵏ` (`k < n`) only if
    every `aₖ = 0`; `ZnOf_monic_of_le_natDegree : ZnOf f n = 2ⁿ` for `n ≤ natDegree f` (does not test `f`).
  * `ZnOf_quadratic_three`: `ZnOf (quadratic c) 3` is the number of pairs of 0/1 words of length 3 whose
    remainder `rho3Q c` is zero; `ZnOf_cubic_four`: the same at length 4 for a cubic.  These depend on `c`;
    a row then counts the 64 (or 256) pairs by `decide +kernel`.
-/

open Polynomial

namespace CoincidenceCount

/-! ## Any monic f, n ≤ natDegree f -/

theorem monic_dvd_digits_iff (f : ℤ[X]) (hm : f.Monic) (n : ℕ) (hn : n ≤ f.natDegree) (a : Fin n → ℤ) :
    f ∣ ∑ k : Fin n, C (a k) * X ^ (k : ℕ) ↔ ∀ j : Fin n, a j = 0 := by
  constructor
  · intro h j
    have hzero : ∑ k : Fin n, C (a k) * X ^ (k : ℕ) = 0 := by
      by_contra hne
      have hdeg : (∑ k : Fin n, C (a k) * X ^ (k : ℕ)).degree < (n : WithBot ℕ) :=
        degree_sum_fin_lt a
      have hnat : (∑ k : Fin n, C (a k) * X ^ (k : ℕ)).natDegree < n :=
        (natDegree_lt_iff_degree_lt hne).2 hdeg
      have hlt : (∑ k : Fin n, C (a k) * X ^ (k : ℕ)).natDegree < f.natDegree :=
        lt_of_lt_of_le hnat hn
      exact hm.not_dvd_of_natDegree_lt hne hlt h
    have hj := coeff_digits n a j
    rw [hzero, coeff_zero] at hj
    exact hj.symm
  · intro h
    have hzero : ∑ k : Fin n, C (a k) * X ^ (k : ℕ) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [h k, map_zero, zero_mul]
    rw [hzero]
    exact dvd_zero _

theorem monic_dvd_iff_eq_of_le (f : ℤ[X]) (hm : f.Monic) (n : ℕ) (hn : n ≤ f.natDegree)
    (w : (Fin n → Fin 2) × (Fin n → Fin 2)) :
    f ∣ ∑ k : Fin n, C (((w.1 k : ℕ) : ℤ) - ((w.2 k : ℕ) : ℤ)) * X ^ (k : ℕ) ↔ w.1 = w.2 := by
  rw [monic_dvd_digits_iff f hm n hn (fun k => ((w.1 k : ℕ) : ℤ) - ((w.2 k : ℕ) : ℤ))]
  constructor
  · intro h
    funext j
    have hj := h j
    apply Fin.ext
    omega
  · intro h j
    rw [h]
    exact sub_self _

/-- From the definition alone, for ANY monic `f`: `ZnOf f n = 2ⁿ` for `n ≤ natDegree f`. -/
theorem ZnOf_monic_of_le_natDegree (f : ℤ[X]) (hm : f.Monic) (n : ℕ) (hn : n ≤ f.natDegree) :
    ZnOf f n = 2 ^ n := by
  unfold ZnOf
  have e : {w : (Fin n → Fin 2) × (Fin n → Fin 2) //
      f ∣ ∑ k : Fin n, C (((w.1 k : ℕ) : ℤ) - ((w.2 k : ℕ) : ℤ)) * X ^ (k : ℕ)}
      ≃ (Fin n → Fin 2) :=
    { toFun := fun w => w.1.1
      invFun := fun u => ⟨(u, u), (monic_dvd_iff_eq_of_le f hm n hn (u, u)).2 rfl⟩
      left_inv := by
        rintro ⟨⟨u, v⟩, h⟩
        have huv : u = v := (monic_dvd_iff_eq_of_le f hm n hn (u, v)).1 h
        subst huv
        rfl
      right_inv := fun u => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  simp

/-! ## Degree 2 -/

theorem quadratic_monic (c : ℤ × ℤ) : (quadratic c).Monic := by
  unfold quadratic
  monicity!

theorem quadratic_natDegree (c : ℤ × ℤ) : (quadratic c).natDegree = 2 := by
  unfold quadratic
  compute_degree!

theorem ZnOf_quadratic_of_le_two (c : ℤ × ℤ) (n : ℕ) (hn : n ≤ 2) : ZnOf (quadratic c) n = 2 ^ n :=
  ZnOf_monic_of_le_natDegree (quadratic c) (quadratic_monic c) n (by rw [quadratic_natDegree]; exact hn)

/-- The digit difference `iₖ − jₖ` of a pair of words of length `n`. -/
def dgn {n : ℕ} (w : (Fin n → Fin 2) × (Fin n → Fin 2)) (k : Fin n) : ℤ :=
  ((w.1 k : ℕ) : ℤ) - ((w.2 k : ℕ) : ℤ)

theorem three_decomp2 (c : ℤ × ℤ) (d : Fin 3 → ℤ) :
    ∑ k : Fin 3, C (d k) * X ^ (k : ℕ)
      = C (d 2) * quadratic c + ∑ k : Fin 2,
          C ((![d 0 - c.1 * d 2, d 1 - c.2 * d 2] : Fin 2 → ℤ) k) * X ^ (k : ℕ) := by
  rw [Fin.sum_univ_three, Fin.sum_univ_two]
  unfold quadratic
  simp
  ring

/-- The remainder of the difference polynomial of a pair of words of length 3 modulo `quadratic c`. -/
def rho3Q (c : ℤ × ℤ) (w : (Fin 3 → Fin 2) × (Fin 3 → Fin 2)) : Fin 2 → ℤ :=
  ![dgn w 0 - c.1 * dgn w 2, dgn w 1 - c.2 * dgn w 2]

theorem quadratic_dvd_three_iff (c : ℤ × ℤ) (w : (Fin 3 → Fin 2) × (Fin 3 → Fin 2)) :
    quadratic c ∣ ∑ k : Fin 3, C (((w.1 k : ℕ) : ℤ) - ((w.2 k : ℕ) : ℤ)) * X ^ (k : ℕ)
      ↔ ∀ j : Fin 2, rho3Q c w j = 0 := by
  have h := three_decomp2 c (dgn w)
  have h' : ∑ k : Fin 3, C (((w.1 k : ℕ) : ℤ) - ((w.2 k : ℕ) : ℤ)) * X ^ (k : ℕ)
      = C (dgn w 2) * quadratic c + ∑ k : Fin 2, C (rho3Q c w k) * X ^ (k : ℕ) := h
  rw [h', dvd_add_right (dvd_mul_left (quadratic c) (C (dgn w 2)))]
  exact monic_dvd_digits_iff (quadratic c) (quadratic_monic c) 2
    (by rw [quadratic_natDegree]) (rho3Q c w)

/-- `ZnOf (quadratic c) 3` as a count of pairs of words with a decidable condition. -/
theorem ZnOf_quadratic_three (c : ℤ × ℤ) :
    ZnOf (quadratic c) 3
      = Fintype.card {w : (Fin 3 → Fin 2) × (Fin 3 → Fin 2) // ∀ j : Fin 2, rho3Q c w j = 0} := by
  unfold ZnOf
  rw [Nat.card_congr (Equiv.subtypeEquivRight (quadratic_dvd_three_iff c)),
    Nat.card_eq_fintype_card]

/-! ## Degree 3 -/

theorem cubic_monic (c : ℤ × ℤ × ℤ) : (cubic c).Monic := by
  unfold cubic
  monicity!

theorem cubic_natDegree (c : ℤ × ℤ × ℤ) : (cubic c).natDegree = 3 := by
  unfold cubic
  compute_degree!

theorem ZnOf_cubic_of_le_three (c : ℤ × ℤ × ℤ) (n : ℕ) (hn : n ≤ 3) : ZnOf (cubic c) n = 2 ^ n :=
  ZnOf_monic_of_le_natDegree (cubic c) (cubic_monic c) n (by rw [cubic_natDegree]; exact hn)

theorem four_decomp3 (c : ℤ × ℤ × ℤ) (d : Fin 4 → ℤ) :
    ∑ k : Fin 4, C (d k) * X ^ (k : ℕ)
      = C (d 3) * cubic c + ∑ k : Fin 3,
          C ((![d 0 - c.1 * d 3, d 1 - c.2.1 * d 3, d 2 - c.2.2 * d 3] : Fin 3 → ℤ) k)
            * X ^ (k : ℕ) := by
  rw [Fin.sum_univ_four, Fin.sum_univ_three]
  unfold cubic
  simp
  ring

/-- The remainder of the difference polynomial of a pair of words of length 4 modulo `cubic c`. -/
def rho4C (c : ℤ × ℤ × ℤ) (w : (Fin 4 → Fin 2) × (Fin 4 → Fin 2)) : Fin 3 → ℤ :=
  ![dgn w 0 - c.1 * dgn w 3, dgn w 1 - c.2.1 * dgn w 3, dgn w 2 - c.2.2 * dgn w 3]

theorem cubic_dvd_four_iff (c : ℤ × ℤ × ℤ) (w : (Fin 4 → Fin 2) × (Fin 4 → Fin 2)) :
    cubic c ∣ ∑ k : Fin 4, C (((w.1 k : ℕ) : ℤ) - ((w.2 k : ℕ) : ℤ)) * X ^ (k : ℕ)
      ↔ ∀ j : Fin 3, rho4C c w j = 0 := by
  have h := four_decomp3 c (dgn w)
  have h' : ∑ k : Fin 4, C (((w.1 k : ℕ) : ℤ) - ((w.2 k : ℕ) : ℤ)) * X ^ (k : ℕ)
      = C (dgn w 3) * cubic c + ∑ k : Fin 3, C (rho4C c w k) * X ^ (k : ℕ) := h
  rw [h', dvd_add_right (dvd_mul_left (cubic c) (C (dgn w 3)))]
  exact monic_dvd_digits_iff (cubic c) (cubic_monic c) 3 (by rw [cubic_natDegree]) (rho4C c w)

/-- `ZnOf (cubic c) 4` as a count of pairs of words with a decidable condition. -/
theorem ZnOf_cubic_four (c : ℤ × ℤ × ℤ) :
    ZnOf (cubic c) 4
      = Fintype.card {w : (Fin 4 → Fin 2) × (Fin 4 → Fin 2) // ∀ j : Fin 3, rho4C c w j = 0} := by
  unfold ZnOf
  rw [Nat.card_congr (Equiv.subtypeEquivRight (cubic_dvd_four_iff c)),
    Nat.card_eq_fintype_card]

end CoincidenceCount
