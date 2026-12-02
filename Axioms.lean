module
public import Solution
public import CoincidenceCount.Controls
public import CoincidenceCount.Rows.RowQLower
public import CoincidenceCount.Rows.FiveSharp
public import CoincidenceCount.Rows.SixSharp

@[expose] public section
/-!
# Axioms

`#print axioms` for the compared statement (as proved in `Solution.lean`), the definition it uses, the
library theorem behind it, the eleven row theorems, and the uncompared supporting theorems and controls
named in the README and in formalization.yaml. Build with `lake build Axioms`; every line should read
`[propext, Classical.choice, Quot.sound]` or a subset. The list for every theorem of the proof modules is
`CoincidenceCount/AxiomsAll.lean`; for the modules `Rows/RowQWitness`, `Rows/RowQLower`, `Rows/FiveSharp`,
`Rows/SixSharp`, `Gen/Levels` and `Rows/Pisot1Sharp` … `Rows/Pisot6Sharp` (uncompared) the complete list is at the end
of this file (268 theorems, every `theorem` of those modules). The file opens with two `example`s and two `#check`s showing that the
compared theorem and the library theorem `CoincidenceCount.eleven_rows` have the same type, and that
`CoincidenceCount.ZnOf` is the text carried by `Challenge.lean`.
-/

open Polynomial in
/-- The definition is the text of the Challenge, written out (by `rfl`). -/
example : CoincidenceCount.ZnOf = fun (f : ℤ[X]) (n : ℕ) =>
    Nat.card {w : (Fin n → Fin 2) × (Fin n → Fin 2) //
      f ∣ ∑ k : Fin n, C (((w.1 k : ℕ) : ℤ) - ((w.2 k : ℕ) : ℤ)) * X ^ (k : ℕ)} := rfl

/-- The compared theorem (stated in `Solution.lean` with the text of `Challenge.lean`) and the library
theorem `CoincidenceCount.eleven_rows` (the proved statement, renamed) have the same type: the equation
type-checks, and holds by `rfl`. -/
example : @CoincidenceTable.eleven_rows = @CoincidenceCount.eleven_rows := rfl

-- the two types, printed
#check @CoincidenceTable.eleven_rows
#check @CoincidenceCount.eleven_rows

-- the compared statement
#print axioms CoincidenceTable.eleven_rows
-- the definition the statement uses
#print axioms CoincidenceCount.ZnOf
-- the library theorem and the eleven row theorems
#print axioms CoincidenceCount.eleven_rows
#print axioms CoincidenceCount.Row1.Zn_lt
#print axioms CoincidenceCount.Zn_lt
#print axioms CoincidenceCount.Row3.Zn_lt
#print axioms CoincidenceCount.RowQ.Zn_lt
#print axioms CoincidenceCount.Row2.Zn_lt
#print axioms CoincidenceCount.Pisot1.fires
#print axioms CoincidenceCount.Pisot2.fires
#print axioms CoincidenceCount.Pisot3.fires
#print axioms CoincidenceCount.Pisot4.fires
#print axioms CoincidenceCount.Pisot5.fires
#print axioms CoincidenceCount.Pisot6.fires
-- the kernel evaluations of the certificates
#print axioms CoincidenceCount.Row1.row_ok
#print axioms CoincidenceCount.Row2.row_ok
#print axioms CoincidenceCount.Row3.row_ok
#print axioms CoincidenceCount.RowQ.row_ok
#print axioms CoincidenceCount.Pisot1.fires_ok
#print axioms CoincidenceCount.Pisot2.fires_ok
#print axioms CoincidenceCount.Pisot3.fires_ok
#print axioms CoincidenceCount.Pisot4.fires_ok
#print axioms CoincidenceCount.Pisot5.fires_ok
#print axioms CoincidenceCount.Pisot6.fires_ok
-- uncompared supporting theorems
#print axioms CoincidenceCount.eleven_pos_root_unique
#print axioms CoincidenceCount.six_fire_at
#print axioms CoincidenceCount.Zn_eq_ZnOf
#print axioms CoincidenceCount.Zn_eq_walk9
-- controls
#print axioms CoincidenceCount.eleven_pos_real_root_exists
#print axioms CoincidenceCount.eleven_rows_flipped_false
#print axioms CoincidenceCount.four_cannot_be_two
#print axioms CoincidenceCount.one_le_n_needed
#print axioms CoincidenceCount.pos_needed
#print axioms CoincidenceCount.not_every_n_fires
-- the margin of the author's certificate (CoincidenceCount/Rows/RowQ.lean)
#print axioms CoincidenceCount.RowQ.mu_margin
-- UNCOMPARED MODULES, every theorem of each
-- the witness of the author's certificate for the row X⁴ − X − 1 (CoincidenceCount/Rows/RowQWitness.lean)
#print axioms CoincidenceCount.RowQ.predQ_step
#print axioms CoincidenceCount.RowQ.step_predQ
#print axioms CoincidenceCount.RowQ.author_witness_ok
#print axioms CoincidenceCount.RowQ.author_sizes
#print axioms CoincidenceCount.RowQ.Zn_le_by_author_witness
#print axioms CoincidenceCount.RowQ.Zn_lt_by_author_witness
#print axioms CoincidenceCount.RowQ.author_sandwich
#print axioms CoincidenceCount.RowQ.Zn_le_wsum
#print axioms CoincidenceCount.RowQ.author_controls
#print axioms CoincidenceCount.RowQ.left_right_differ
-- the lower bound for the row X⁴ − X − 1, finite form (CoincidenceCount/Rows/RowQLower.lean)
#print axioms CoincidenceCount.RowQ.reach_ok
#print axioms CoincidenceCount.RowQ.wsum_le
#print axioms CoincidenceCount.RowQ.Zn_lower
#print axioms CoincidenceCount.RowQ.Zn_two_sided
#print axioms CoincidenceCount.RowQ.lower_constants_pos
#print axioms CoincidenceCount.RowQ.author_v_max
#print axioms CoincidenceCount.RowQ.Zn_lower_explicit
#print axioms CoincidenceCount.RowQ.Zn_le_mu_pow
#print axioms CoincidenceCount.RowQ.theta_pow_le
#print axioms CoincidenceCount.RowQ.width_lt
#print axioms CoincidenceCount.RowQ.right_fails_at_theta
-- five rows of the second group at smaller explicit n (CoincidenceCount/Rows/FiveSharp.lean)
#print axioms CoincidenceCount.five_fire_at_sharp
-- the six rows of the second group at smaller explicit n (CoincidenceCount/Rows/SixSharp.lean)
#print axioms CoincidenceCount.six_fire_at_sharp
-- the level-tree layer (CoincidenceCount/Gen/Levels.lean)
#print axioms CoincidenceCount.lvl0_bound
#print axioms CoincidenceCount.lvlStep_bound
#print axioms CoincidenceCount.walksA_weighted_lower_base
#print axioms CoincidenceCount.ZnOf_lower_of_level
#print axioms CoincidenceCount.ZnOf_ge_of_level
#print axioms CoincidenceCount.ZnOf_quadratic_lower_level
#print axioms CoincidenceCount.ZnOf_cubic_lower_level
#print axioms CoincidenceCount.ZnOf_quartic_lower_level
#print axioms CoincidenceCount.ZnOf_quadratic_ge_of_level
#print axioms CoincidenceCount.ZnOf_cubic_ge_of_level
#print axioms CoincidenceCount.ZnOf_quartic_ge_of_level
-- CoincidenceCount/Rows/Pisot1Sharp.lean (X² − X − 1, n = 125)
#print axioms CoincidenceCount.Pisot1.lb0
#print axioms CoincidenceCount.Pisot1.lb1
#print axioms CoincidenceCount.Pisot1.lb2
#print axioms CoincidenceCount.Pisot1.lb3
#print axioms CoincidenceCount.Pisot1.lb4
#print axioms CoincidenceCount.Pisot1.lb5
#print axioms CoincidenceCount.Pisot1.lb6
#print axioms CoincidenceCount.Pisot1.lb7
#print axioms CoincidenceCount.Pisot1.lb8
#print axioms CoincidenceCount.Pisot1.lb9
#print axioms CoincidenceCount.Pisot1.lb10
#print axioms CoincidenceCount.Pisot1.lb11
#print axioms CoincidenceCount.Pisot1.lb12
#print axioms CoincidenceCount.Pisot1.lb13
#print axioms CoincidenceCount.Pisot1.lb14
#print axioms CoincidenceCount.Pisot1.lb15
#print axioms CoincidenceCount.Pisot1.lb16
#print axioms CoincidenceCount.Pisot1.lb17
#print axioms CoincidenceCount.Pisot1.lb18
#print axioms CoincidenceCount.Pisot1.lb19
#print axioms CoincidenceCount.Pisot1.lb20
#print axioms CoincidenceCount.Pisot1.base_ok
#print axioms CoincidenceCount.Pisot1.Zn_lower_sharp
#print axioms CoincidenceCount.Pisot1.hN_sharp
#print axioms CoincidenceCount.Pisot1.hN_sharp_fails_below
#print axioms CoincidenceCount.Pisot1.n1_eq
#print axioms CoincidenceCount.Pisot1.fires_at_sharp
#print axioms CoincidenceCount.Pisot1.Zn_ge_builder
#print axioms CoincidenceCount.Pisot1.base_fails_above
#print axioms CoincidenceCount.Pisot1.level_sizes
-- CoincidenceCount/Rows/Pisot2Sharp.lean (X³ − X² − X − 1, n = 15)
#print axioms CoincidenceCount.Pisot2.lb0
#print axioms CoincidenceCount.Pisot2.lb1
#print axioms CoincidenceCount.Pisot2.lb2
#print axioms CoincidenceCount.Pisot2.lb3
#print axioms CoincidenceCount.Pisot2.lb4
#print axioms CoincidenceCount.Pisot2.lb5
#print axioms CoincidenceCount.Pisot2.lb6
#print axioms CoincidenceCount.Pisot2.lb7
#print axioms CoincidenceCount.Pisot2.lb8
#print axioms CoincidenceCount.Pisot2.lb9
#print axioms CoincidenceCount.Pisot2.lb10
#print axioms CoincidenceCount.Pisot2.lb11
#print axioms CoincidenceCount.Pisot2.lb12
#print axioms CoincidenceCount.Pisot2.base_ok
#print axioms CoincidenceCount.Pisot2.Zn_lower_sharp
#print axioms CoincidenceCount.Pisot2.hN_sharp
#print axioms CoincidenceCount.Pisot2.hN_sharp_fails_below
#print axioms CoincidenceCount.Pisot2.n1_eq
#print axioms CoincidenceCount.Pisot2.fires_at_sharp
#print axioms CoincidenceCount.Pisot2.Zn_ge_builder
#print axioms CoincidenceCount.Pisot2.base_fails_above
#print axioms CoincidenceCount.Pisot2.level_sizes
-- CoincidenceCount/Rows/Pisot3Sharp.lean (X⁴ − X³ − X² − X − 1, n = 13)
#print axioms CoincidenceCount.Pisot3.lb0
#print axioms CoincidenceCount.Pisot3.lb1
#print axioms CoincidenceCount.Pisot3.lb2
#print axioms CoincidenceCount.Pisot3.lb3
#print axioms CoincidenceCount.Pisot3.lb4
#print axioms CoincidenceCount.Pisot3.lb5
#print axioms CoincidenceCount.Pisot3.lb6
#print axioms CoincidenceCount.Pisot3.lb7
#print axioms CoincidenceCount.Pisot3.lb8
#print axioms CoincidenceCount.Pisot3.lb9
#print axioms CoincidenceCount.Pisot3.lb10
#print axioms CoincidenceCount.Pisot3.lb11
#print axioms CoincidenceCount.Pisot3.lb12
#print axioms CoincidenceCount.Pisot3.base_ok
#print axioms CoincidenceCount.Pisot3.Zn_lower_sharp
#print axioms CoincidenceCount.Pisot3.hN_sharp
#print axioms CoincidenceCount.Pisot3.hN_sharp_fails_below
#print axioms CoincidenceCount.Pisot3.n1_eq
#print axioms CoincidenceCount.Pisot3.fires_at_sharp
#print axioms CoincidenceCount.Pisot3.Zn_ge_builder
#print axioms CoincidenceCount.Pisot3.base_fails_above
#print axioms CoincidenceCount.Pisot3.level_sizes
-- CoincidenceCount/Rows/Pisot4Sharp.lean (X³ − X² − 1, n = 3541)
#print axioms CoincidenceCount.Pisot4.lb0
#print axioms CoincidenceCount.Pisot4.lb1
#print axioms CoincidenceCount.Pisot4.lb2
#print axioms CoincidenceCount.Pisot4.lb3
#print axioms CoincidenceCount.Pisot4.lb4
#print axioms CoincidenceCount.Pisot4.lb5
#print axioms CoincidenceCount.Pisot4.lb6
#print axioms CoincidenceCount.Pisot4.lb7
#print axioms CoincidenceCount.Pisot4.lb8
#print axioms CoincidenceCount.Pisot4.lb9
#print axioms CoincidenceCount.Pisot4.lb10
#print axioms CoincidenceCount.Pisot4.lb11
#print axioms CoincidenceCount.Pisot4.lb12
#print axioms CoincidenceCount.Pisot4.lb13
#print axioms CoincidenceCount.Pisot4.lb14
#print axioms CoincidenceCount.Pisot4.lb15
#print axioms CoincidenceCount.Pisot4.lb16
#print axioms CoincidenceCount.Pisot4.lb17
#print axioms CoincidenceCount.Pisot4.lb18
#print axioms CoincidenceCount.Pisot4.lb19
#print axioms CoincidenceCount.Pisot4.lb20
#print axioms CoincidenceCount.Pisot4.lb21
#print axioms CoincidenceCount.Pisot4.lb22
#print axioms CoincidenceCount.Pisot4.lb23
#print axioms CoincidenceCount.Pisot4.lb24
#print axioms CoincidenceCount.Pisot4.lb25
#print axioms CoincidenceCount.Pisot4.lb26
#print axioms CoincidenceCount.Pisot4.lb27
#print axioms CoincidenceCount.Pisot4.lb28
#print axioms CoincidenceCount.Pisot4.lb29
#print axioms CoincidenceCount.Pisot4.lb30
#print axioms CoincidenceCount.Pisot4.base_ok
#print axioms CoincidenceCount.Pisot4.Zn_lower_sharp
#print axioms CoincidenceCount.Pisot4.hN_sharp
#print axioms CoincidenceCount.Pisot4.hN_sharp_fails_below
#print axioms CoincidenceCount.Pisot4.n1_eq
#print axioms CoincidenceCount.Pisot4.fires_at_sharp
#print axioms CoincidenceCount.Pisot4.Zn_ge_builder
#print axioms CoincidenceCount.Pisot4.base_fails_above
#print axioms CoincidenceCount.Pisot4.level_sizes
-- CoincidenceCount/Rows/Pisot5Sharp.lean (X³ − X − 1, n = 640049)
#print axioms CoincidenceCount.Pisot5.lb0
#print axioms CoincidenceCount.Pisot5.lb1
#print axioms CoincidenceCount.Pisot5.lb2
#print axioms CoincidenceCount.Pisot5.lb3
#print axioms CoincidenceCount.Pisot5.lb4
#print axioms CoincidenceCount.Pisot5.lb5
#print axioms CoincidenceCount.Pisot5.lb6
#print axioms CoincidenceCount.Pisot5.lb7
#print axioms CoincidenceCount.Pisot5.lb8
#print axioms CoincidenceCount.Pisot5.lb9
#print axioms CoincidenceCount.Pisot5.lb10
#print axioms CoincidenceCount.Pisot5.lb11
#print axioms CoincidenceCount.Pisot5.lb12
#print axioms CoincidenceCount.Pisot5.lb13
#print axioms CoincidenceCount.Pisot5.lb14
#print axioms CoincidenceCount.Pisot5.lb15
#print axioms CoincidenceCount.Pisot5.lb16
#print axioms CoincidenceCount.Pisot5.lb17
#print axioms CoincidenceCount.Pisot5.lb18
#print axioms CoincidenceCount.Pisot5.lb19
#print axioms CoincidenceCount.Pisot5.lb20
#print axioms CoincidenceCount.Pisot5.lb21
#print axioms CoincidenceCount.Pisot5.lb22
#print axioms CoincidenceCount.Pisot5.lb23
#print axioms CoincidenceCount.Pisot5.lb24
#print axioms CoincidenceCount.Pisot5.lb25
#print axioms CoincidenceCount.Pisot5.lb26
#print axioms CoincidenceCount.Pisot5.lb27
#print axioms CoincidenceCount.Pisot5.lb28
#print axioms CoincidenceCount.Pisot5.lb29
#print axioms CoincidenceCount.Pisot5.lb30
#print axioms CoincidenceCount.Pisot5.lb31
#print axioms CoincidenceCount.Pisot5.lb32
#print axioms CoincidenceCount.Pisot5.lb33
#print axioms CoincidenceCount.Pisot5.lb34
#print axioms CoincidenceCount.Pisot5.lb35
#print axioms CoincidenceCount.Pisot5.lb36
#print axioms CoincidenceCount.Pisot5.lb37
#print axioms CoincidenceCount.Pisot5.lb38
#print axioms CoincidenceCount.Pisot5.lb39
#print axioms CoincidenceCount.Pisot5.lb40
#print axioms CoincidenceCount.Pisot5.lb41
#print axioms CoincidenceCount.Pisot5.lb42
#print axioms CoincidenceCount.Pisot5.lb43
#print axioms CoincidenceCount.Pisot5.lb44
#print axioms CoincidenceCount.Pisot5.lb45
#print axioms CoincidenceCount.Pisot5.lb46
#print axioms CoincidenceCount.Pisot5.lb47
#print axioms CoincidenceCount.Pisot5.lb48
#print axioms CoincidenceCount.Pisot5.lb49
#print axioms CoincidenceCount.Pisot5.lb50
#print axioms CoincidenceCount.Pisot5.base_ok
#print axioms CoincidenceCount.Pisot5.Zn_lower_sharp
#print axioms CoincidenceCount.Pisot5.hN_sharp
#print axioms CoincidenceCount.Pisot5.hN_sharp_fails_below
#print axioms CoincidenceCount.Pisot5.n1_eq
#print axioms CoincidenceCount.Pisot5.fires_at_sharp
#print axioms CoincidenceCount.Pisot5.Zn_ge_builder
#print axioms CoincidenceCount.Pisot5.base_fails_above
#print axioms CoincidenceCount.Pisot5.level_sizes
-- CoincidenceCount/Rows/Pisot6Sharp.lean (X⁴ − X³ − 1, n = 708944)
#print axioms CoincidenceCount.Pisot6.lb0
#print axioms CoincidenceCount.Pisot6.lb1
#print axioms CoincidenceCount.Pisot6.lb2
#print axioms CoincidenceCount.Pisot6.lb3
#print axioms CoincidenceCount.Pisot6.lb4
#print axioms CoincidenceCount.Pisot6.lb5
#print axioms CoincidenceCount.Pisot6.lb6
#print axioms CoincidenceCount.Pisot6.lb7
#print axioms CoincidenceCount.Pisot6.lb8
#print axioms CoincidenceCount.Pisot6.lb9
#print axioms CoincidenceCount.Pisot6.lb10
#print axioms CoincidenceCount.Pisot6.lb11
#print axioms CoincidenceCount.Pisot6.lb12
#print axioms CoincidenceCount.Pisot6.lb13
#print axioms CoincidenceCount.Pisot6.lb14
#print axioms CoincidenceCount.Pisot6.lb15
#print axioms CoincidenceCount.Pisot6.lb16
#print axioms CoincidenceCount.Pisot6.lb17
#print axioms CoincidenceCount.Pisot6.lb18
#print axioms CoincidenceCount.Pisot6.lb19
#print axioms CoincidenceCount.Pisot6.lb20
#print axioms CoincidenceCount.Pisot6.lb21
#print axioms CoincidenceCount.Pisot6.lb22
#print axioms CoincidenceCount.Pisot6.lb23
#print axioms CoincidenceCount.Pisot6.lb24
#print axioms CoincidenceCount.Pisot6.lb25
#print axioms CoincidenceCount.Pisot6.lb26
#print axioms CoincidenceCount.Pisot6.lb27
#print axioms CoincidenceCount.Pisot6.lb28
#print axioms CoincidenceCount.Pisot6.lb29
#print axioms CoincidenceCount.Pisot6.lb30
#print axioms CoincidenceCount.Pisot6.lb31
#print axioms CoincidenceCount.Pisot6.lb32
#print axioms CoincidenceCount.Pisot6.lb33
#print axioms CoincidenceCount.Pisot6.lb34
#print axioms CoincidenceCount.Pisot6.lb35
#print axioms CoincidenceCount.Pisot6.lb36
#print axioms CoincidenceCount.Pisot6.lb37
#print axioms CoincidenceCount.Pisot6.lb38
#print axioms CoincidenceCount.Pisot6.lb39
#print axioms CoincidenceCount.Pisot6.lb40
#print axioms CoincidenceCount.Pisot6.lb41
#print axioms CoincidenceCount.Pisot6.lb42
#print axioms CoincidenceCount.Pisot6.lb43
#print axioms CoincidenceCount.Pisot6.lb44
#print axioms CoincidenceCount.Pisot6.lb45
#print axioms CoincidenceCount.Pisot6.lb46
#print axioms CoincidenceCount.Pisot6.lb47
#print axioms CoincidenceCount.Pisot6.lb48
#print axioms CoincidenceCount.Pisot6.lb49
#print axioms CoincidenceCount.Pisot6.lb50
#print axioms CoincidenceCount.Pisot6.base_ok
#print axioms CoincidenceCount.Pisot6.Zn_lower_sharp
#print axioms CoincidenceCount.Pisot6.hN_sharp
#print axioms CoincidenceCount.Pisot6.hN_sharp_fails_below
#print axioms CoincidenceCount.Pisot6.n1_eq
#print axioms CoincidenceCount.Pisot6.fires_at_sharp
#print axioms CoincidenceCount.Pisot6.Zn_ge_builder
#print axioms CoincidenceCount.Pisot6.base_fails_above
#print axioms CoincidenceCount.Pisot6.level_sizes
