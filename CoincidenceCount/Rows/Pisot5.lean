module
public import CoincidenceCount.Gen.Fires
public import CoincidenceCount.Gen.SmallDeg

@[expose] public section
/-!
# CoincidenceCount.Rows.Pisot5

Generated (row 5) by a script from the author's coincidence-graph builder (neither is in this repository) for the
general layer CoincidenceCount/Gen/Fires.lean, CoincidenceCount/Gen/SmallDeg.lean.  The script is not trusted: the kernel
re-checks everything (`fires_ok`, `hN`, the root lemmas, the counts).

f = X ^ 3 - X - 1   (degree 3; coefficient tuple c = (c₀, …) = (-1, -1, 0)).   THE TEST FIRES.
Builder: raw 181 states, trimmed 179, 399 edges.  Here: the 179 trimmed states with a weight `u` (a RIGHT
vector: `θ·u(s) ≤ 2u(s₀) + u(s₁) + u(s₋₁)`, successors outside the list counting 0) and with their depth
to `0` (largest depth 13).  States are written with four coordinates; the unused ones are 0.
No trap, no archimedean test: the lower direction needs neither.
-/

open Polynomial

namespace CoincidenceCount.Pisot5

/-- The coefficients of `f` below the leading one, constant term first. -/
def c : ℤ × ℤ × ℤ := (-1, -1, 0)

theorem f_eq : (X ^ 3 - X - 1 : ℤ[X]) = cubic c := by
  show (X ^ 3 - X - 1 : ℤ[X]) = X ^ 3 + C (0 : ℤ) * X ^ 2 + C (-1 : ℤ) * X + C (-1 : ℤ)
  simp only [map_neg, map_one, map_zero]
  ring

/-- `θ = thNum/thDen ≈ 3.0195190526`: the lower constant of the weight vector, rounded down. -/
def thNum : ℕ := 30195190526
def thDen : ℕ := 10000000000

/-- The largest weight (it is the weight of the state `0`). -/
def uMax : ℕ := 1000000000000000000000000000000

/-- The largest depth to `0`. -/
def depthMax : ℕ := 13

/-- `betaNum/betaDen ≈ 1.3247179572`: a rational lower bound of the positive root `β`. -/
def betaNum : ℕ := 13247179572
def betaDen : ℕ := 10000000000

/-- The number of steps after the delay `depthMax`; the explicit `n` is `depthMax + nSteps = 624422559675`. -/
def nSteps : ℕ := 624422559662

section Data
local notation "L" => STree.leaf
local notation "N" => STree.node

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- The 179 trimmed states (the builder's), as a search tree, each with its weight `u` (the exact integer
power iterate `A^200 𝟙`, rounded down to scale 10^30). -/
def ut : STree :=
  (N (N (N (N (N (N (N (N L (-5, -1, 2, 0) 190868464037688920822061583 L) (-4, -3, 3, 0)
  712941944163306216019151215 L) (-4, -2, 3, 0) 263522033485286951267817390443 (N (N L (-4, -1, 2, 0)
  88821384744086620255138894859 L) (-4, -1, 3, 0) 997576704981369170810331843433 L)) (-4, 0, 1, 0)
  17411249150722236640474198830 (N (N (N L (-4, 0, 2, 0) 853489467108882248854654327013 L) (-4, 0, 3, 0)
  333001887435125508164768834954 L) (-4, 1, 0, 0) 1009441363241529986221734045 (N (N L (-4, 1, 1, 0)
  566629806904676891045448076317 L) (-4, 1, 2, 0) 628306485002971673917440282398 L))) (-4, 1, 3, 0)
  2152741783834065220160661171 (N (N (N (N L (-3, -3, 3, 0) 120792478390159967095835306219 L) (-3, -2, 2, 0)
  27790375785109137167679876091 L) (-3, -2, 3, 0) 907136322527383744657054803438 (N (N L (-3, -2, 4, 0)
  271589388863126083028877784606 L) (-3, -1, 1, 0) 2509533080829226529448022191 L)) (-3, -1, 2, 0)
  642235696217426914898377139761 (N (N (N L (-3, -1, 3, 0) 552634181062117542657508212266 L) (-3, -1, 4, 0)
  831103575460878049340606837 L) (-3, 0, 0, 0) 1699462489890470164907253 (N L (-3, 0, 1, 0)
  345027639368632107933620855205 L)))) (-3, 0, 2, 0) 842536448732505807947710776035 (N (N (N (N (N L
  (-3, 0, 3, 0) 15866651240356581484978705150 L) (-3, 1, 0, 0) 132639390913750766342430177326 L)
  (-3, 1, 1, 0) 995787415441970429436689922613 (N (N L (-3, 1, 2, 0) 83631020878049173833220762571 L)
  (-3, 2, -1, 0) 31988911417907828768877233137 L)) (-3, 2, 0, 0) 922301945728427616955914372108 (N (N (N L
  (-3, 2, 1, 0) 253042697615843456362790550936 L) (-3, 3, 1, 0) 576330963711743890931345277 L) (-2, -3, 2, 0)
  5254694858253790398152358406 (N L (-2, -3, 3, 0) 716034570899141643050201306293 L))) (-2, -2, 1, 0)
  46786968462528663042032572 (N (N (N (N L (-2, -2, 2, 0) 413155822867932523856976634965 L) (-2, -2, 3, 0)
  778595862380877151882013078218 L) (-2, -2, 4, 0) 9203576894381388158817085177 (N (N L (-2, -1, 1, 0)
  173842030422019633012082881959 L) (-2, -1, 2, 0) 977692263594171032771799499563 L)) (-2, -1, 3, 0)
  59234962080049207899475595130 (N (N (N L (-2, 0, 0, 0) 47906256797021428957650310888 L) (-2, 0, 1, 0)
  961222910974420195936360137582 L) (-2, 0, 2, 0) 200553044647925510549598634172 (N L (-2, 1, -1, 0)
  6500244831721589382883981714 L))))) (-2, 1, 0, 0) 739217320487856060834082002894 (N (N (N (N (N (N L
  (-2, 1, 1, 0) 453997229381916399220047830696 L) (-2, 1, 2, 0) 141274142688315670557996826 L) (-2, 2, -2, 0)
  91154812507765544434143108 (N (N L (-2, 2, -1, 0) 436267776603158238385014248523 L) (-2, 2, 0, 0)
  756374019484672758733950988140 L)) (-2, 2, 1, 0) 7577582950817998303670862771 (N (N (N L (-2, 3, -1, 0)
  968818001104791350498693892255 L) (-2, 3, 0, 0) 52563335422297905374219568625 L) (-1, -4, 2, 0)
  275243693107889234006872115 (N (N L (-1, -3, 2, 0) 222260429015879602575137113088 L) (-1, -3, 3, 0)
  945975332864546219596801717285 L))) (-1, -2, 1, 0) 68995003073089842314584266580 (N (N (N (N L
  (-1, -2, 2, 0) 987198705889558850736788568416 L) (-1, -2, 3, 0) 155235508127314959003008548019 L)
  (-1, -1, 0, 0) 11743938751837286926572788813 (N (N L (-1, -1, 1, 0) 807022220261942228509787638611 L)
  (-1, -1, 2, 0) 383245077778664901862222335956 L)) (-1, -1, 3, 0) 15494841279930120982852292 (N (N (N L
  (-1, 0, -1, 0) 426579965494090468092562354 L) (-1, 0, 0, 0) 509759526324740257865051610837 L) (-1, 0, 1, 0)
  684686956233125005379098000652 (N L (-1, 0, 2, 0) 3889340834439363502837391878 L)))) (-1, 1, -1, 0)
  239524971270352788787412401229 (N (N (N (N (N L (-1, 1, 0, 0) 932980827609970658032368984573 L)
  (-1, 1, 1, 0) 35461046814321247276023086950 L) (-1, 2, -2, 0) 77088375557075234992700659222 (N (N L
  (-1, 2, -1, 0) 992658937745473760387434982900 L) (-1, 2, 0, 0) 142077722473148953685505210757 L))
  (-1, 3, -2, 0) 827561247166293609855728717378 (N (N (N L (-1, 3, -1, 0) 361251941763353516833322716261 L)
  (-1, 3, 0, 0) 5131559367487399830573061 L) (-1, 4, -1, 0) 3048027428840264768223230709 (N L (0, -4, 2, 0)
  96040640113673419164912128113 L))) (0, -3, 1, 0) 19627613116269655467017581427 (N (N (N (N L (0, -3, 2, 0)
  867543310620250569170526308849 L) (0, -3, 3, 0) 317379176257468864077958748133 L) (0, -2, 0, 0)
  1288066333287964137806321682 (N (N L (0, -2, 1, 0) 585213421221507477083620044506 L) (0, -2, 2, 0)
  609799340658202359756415783585 L)) (0, -2, 3, 0) 1740242325559447046354537925 (N (N (N L (0, -1, 0, 0)
  297251917822659841335849918568 L) (0, -1, 1, 0) 885303096596345939437468602940 L) (0, -1, 2, 0)
  22880656093026817345322762672 (N L (0, 0, -1, 0) 106222146551749990635464387415 L)))))) (0, 0, 0, 0)
  1000000000000000000000000000000 (N (N (N (N (N (N (N L (0, 0, 1, 0) 106222146551749990635464387415 L)
  (0, 1, -2, 0) 22880656093026817345322762672 L) (0, 1, -1, 0) 885303096596345939437468602940 (N (N L
  (0, 1, 0, 0) 297251917822659841335849918568 L) (0, 2, -3, 0) 1740242325559447046354537925 L)) (0, 2, -2, 0)
  609799340658202359756415783585 (N (N (N L (0, 2, -1, 0) 585213421221507477083620044506 L) (0, 2, 0, 0)
  1288066333287964137806321682 L) (0, 3, -3, 0) 317379176257468864077958748133 (N (N L (0, 3, -2, 0)
  867543310620250569170526308849 L) (0, 3, -1, 0) 19627613116269655467017581427 L))) (0, 4, -2, 0)
  96040640113673419164912128113 (N (N (N (N L (1, -4, 1, 0) 3048027428840264768223230709 L) (1, -3, 0, 0)
  5131559367487399830573061 L) (1, -3, 1, 0) 361251941763353516833322716261 (N (N L (1, -3, 2, 0)
  827561247166293609855728717378 L) (1, -2, 0, 0) 142077722473148953685505210757 L)) (1, -2, 1, 0)
  992658937745473760387434982900 (N (N (N L (1, -2, 2, 0) 77088375557075234992700659222 L) (1, -1, -1, 0)
  35461046814321247276023086950 L) (1, -1, 0, 0) 932980827609970658032368984573 (N L (1, -1, 1, 0)
  239524971270352788787412401229 L)))) (1, 0, -2, 0) 3889340834439363502837391878 (N (N (N (N (N L
  (1, 0, -1, 0) 684686956233125005379098000652 L) (1, 0, 0, 0) 509759526324740257865051610837 L) (1, 0, 1, 0)
  426579965494090468092562354 (N (N L (1, 1, -3, 0) 15494841279930120982852292 L) (1, 1, -2, 0)
  383245077778664901862222335956 L)) (1, 1, -1, 0) 807022220261942228509787638611 (N (N (N L (1, 1, 0, 0)
  11743938751837286926572788813 L) (1, 2, -3, 0) 155235508127314959003008548019 L) (1, 2, -2, 0)
  987198705889558850736788568416 (N L (1, 2, -1, 0) 68995003073089842314584266580 L))) (1, 3, -3, 0)
  945975332864546219596801717285 (N (N (N (N L (1, 3, -2, 0) 222260429015879602575137113088 L) (1, 4, -2, 0)
  275243693107889234006872115 L) (2, -3, 0, 0) 52563335422297905374219568625 (N (N L (2, -3, 1, 0)
  968818001104791350498693892255 L) (2, -2, -1, 0) 7577582950817998303670862771 L)) (2, -2, 0, 0)
  756374019484672758733950988140 (N (N (N L (2, -2, 1, 0) 436267776603158238385014248523 L) (2, -2, 2, 0)
  91154812507765544434143108 L) (2, -1, -2, 0) 141274142688315670557996826 (N L (2, -1, -1, 0)
  453997229381916399220047830696 L))))) (2, -1, 0, 0) 739217320487856060834082002894 (N (N (N (N (N (N L
  (2, -1, 1, 0) 6500244831721589382883981714 L) (2, 0, -2, 0) 200553044647925510549598634172 L) (2, 0, -1, 0)
  961222910974420195936360137582 (N (N L (2, 0, 0, 0) 47906256797021428957650310888 L) (2, 1, -3, 0)
  59234962080049207899475595130 L)) (2, 1, -2, 0) 977692263594171032771799499563 (N (N (N L (2, 1, -1, 0)
  173842030422019633012082881959 L) (2, 2, -4, 0) 9203576894381388158817085177 L) (2, 2, -3, 0)
  778595862380877151882013078218 (N (N L (2, 2, -2, 0) 413155822867932523856976634965 L) (2, 2, -1, 0)
  46786968462528663042032572 L))) (2, 3, -3, 0) 716034570899141643050201306293 (N (N (N (N L (2, 3, -2, 0)
  5254694858253790398152358406 L) (3, -3, -1, 0) 576330963711743890931345277 L) (3, -2, -1, 0)
  253042697615843456362790550936 (N (N L (3, -2, 0, 0) 922301945728427616955914372108 L) (3, -2, 1, 0)
  31988911417907828768877233137 L)) (3, -1, -2, 0) 83631020878049173833220762571 (N (N (N L (3, -1, -1, 0)
  995787415441970429436689922613 L) (3, -1, 0, 0) 132639390913750766342430177326 L) (3, 0, -3, 0)
  15866651240356581484978705150 (N L (3, 0, -2, 0) 842536448732505807947710776035 L)))) (3, 0, -1, 0)
  345027639368632107933620855205 (N (N (N (N (N L (3, 0, 0, 0) 1699462489890470164907253 L) (3, 1, -4, 0)
  831103575460878049340606837 L) (3, 1, -3, 0) 552634181062117542657508212266 (N (N L (3, 1, -2, 0)
  642235696217426914898377139761 L) (3, 1, -1, 0) 2509533080829226529448022191 L)) (3, 2, -4, 0)
  271589388863126083028877784606 (N (N (N L (3, 2, -3, 0) 907136322527383744657054803438 L) (3, 2, -2, 0)
  27790375785109137167679876091 L) (3, 3, -3, 0) 120792478390159967095835306219 (N L (4, -1, -3, 0)
  2152741783834065220160661171 L))) (4, -1, -2, 0) 628306485002971673917440282398 (N (N (N (N L
  (4, -1, -1, 0) 566629806904676891045448076317 L) (4, -1, 0, 0) 1009441363241529986221734045 L)
  (4, 0, -3, 0) 333001887435125508164768834954 (N (N L (4, 0, -2, 0) 853489467108882248854654327013 L)
  (4, 0, -1, 0) 17411249150722236640474198830 L)) (4, 1, -3, 0) 997576704981369170810331843433 (N (N (N L
  (4, 1, -2, 0) 88821384744086620255138894859 L) (4, 2, -3, 0) 263522033485286951267817390443 L)
  (4, 3, -3, 0) 712941944163306216019151215 (N L (5, 1, -2, 0) 190868464037688920822061583 L)))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- The same states, each with its depth to `0` (the least number of steps `h ↦ X·h + d` leading to `0`
inside the list). -/
def dt : STree :=
  (N (N (N (N (N (N (N (N L (-5, -1, 2, 0) 10 L) (-4, -3, 3, 0) 10 L) (-4, -2, 3, 0) 6 (N (N L (-4, -1, 2, 0)
  6 L) (-4, -1, 3, 0) 5 L)) (-4, 0, 1, 0) 8 (N (N (N L (-4, 0, 2, 0) 5 L) (-4, 0, 3, 0) 5 L) (-4, 1, 0, 0) 9
  (N (N L (-4, 1, 1, 0) 5 L) (-4, 1, 2, 0) 5 L))) (-4, 1, 3, 0) 9 (N (N (N (N L (-3, -3, 3, 0) 6 L)
  (-3, -2, 2, 0) 6 L) (-3, -2, 3, 0) 5 (N (N L (-3, -2, 4, 0) 6 L) (-3, -1, 1, 0) 8 L)) (-3, -1, 2, 0) 5 (N
  (N (N L (-3, -1, 3, 0) 4 L) (-3, -1, 4, 0) 9 L) (-3, 0, 0, 0) 13 (N L (-3, 0, 1, 0) 5 L)))) (-3, 0, 2, 0) 4
  (N (N (N (N (N L (-3, 0, 3, 0) 6 L) (-3, 1, 0, 0) 5 L) (-3, 1, 1, 0) 4 (N (N L (-3, 1, 2, 0) 5 L)
  (-3, 2, -1, 0) 8 L)) (-3, 2, 0, 0) 5 (N (N (N L (-3, 2, 1, 0) 5 L) (-3, 3, 1, 0) 9 L) (-2, -3, 2, 0) 7 (N L
  (-2, -3, 3, 0) 5 L))) (-2, -2, 1, 0) 10 (N (N (N (N L (-2, -2, 2, 0) 5 L) (-2, -2, 3, 0) 3 L)
  (-2, -2, 4, 0) 7 (N (N L (-2, -1, 1, 0) 5 L) (-2, -1, 2, 0) 2 L)) (-2, -1, 3, 0) 6 (N (N (N L (-2, 0, 0, 0)
  5 L) (-2, 0, 1, 0) 3 L) (-2, 0, 2, 0) 4 (N L (-2, 1, -1, 0) 8 L))))) (-2, 1, 0, 0) 4 (N (N (N (N (N (N L
  (-2, 1, 1, 0) 4 L) (-2, 1, 2, 0) 9 L) (-2, 2, -2, 0) 11 (N (N L (-2, 2, -1, 0) 5 L) (-2, 2, 0, 0) 4 L))
  (-2, 2, 1, 0) 7 (N (N (N L (-2, 3, -1, 0) 5 L) (-2, 3, 0, 0) 7 L) (-1, -4, 2, 0) 10 (N (N L (-1, -3, 2, 0)
  5 L) (-1, -3, 3, 0) 4 L))) (-1, -2, 1, 0) 5 (N (N (N (N L (-1, -2, 2, 0) 3 L) (-1, -2, 3, 0) 6 L)
  (-1, -1, 0, 0) 5 (N (N L (-1, -1, 1, 0) 2 L) (-1, -1, 2, 0) 3 L)) (-1, -1, 3, 0) 11 (N (N (N L
  (-1, 0, -1, 0) 8 L) (-1, 0, 0, 0) 3 L) (-1, 0, 1, 0) 1 (N L (-1, 0, 2, 0) 6 L)))) (-1, 1, -1, 0) 4 (N (N (N
  (N (N L (-1, 1, 0, 0) 3 L) (-1, 1, 1, 0) 4 L) (-1, 2, -2, 0) 6 (N (N L (-1, 2, -1, 0) 4 L) (-1, 2, 0, 0) 4
  L)) (-1, 3, -2, 0) 5 (N (N (N L (-1, 3, -1, 0) 4 L) (-1, 3, 0, 0) 12 L) (-1, 4, -1, 0) 8 (N L (0, -4, 2, 0)
  7 L))) (0, -3, 1, 0) 7 (N (N (N (N L (0, -3, 2, 0) 4 L) (0, -3, 3, 0) 6 L) (0, -2, 0, 0) 7 (N (N L
  (0, -2, 1, 0) 3 L) (0, -2, 2, 0) 4 L)) (0, -2, 3, 0) 8 (N (N (N L (0, -1, 0, 0) 2 L) (0, -1, 1, 0) 3 L)
  (0, -1, 2, 0) 6 (N L (0, 0, -1, 0) 3 L)))))) (0, 0, 0, 0) 0 (N (N (N (N (N (N (N L (0, 0, 1, 0) 3 L)
  (0, 1, -2, 0) 6 L) (0, 1, -1, 0) 3 (N (N L (0, 1, 0, 0) 2 L) (0, 2, -3, 0) 8 L)) (0, 2, -2, 0) 4 (N (N (N L
  (0, 2, -1, 0) 3 L) (0, 2, 0, 0) 7 L) (0, 3, -3, 0) 6 (N (N L (0, 3, -2, 0) 4 L) (0, 3, -1, 0) 7 L)))
  (0, 4, -2, 0) 7 (N (N (N (N L (1, -4, 1, 0) 8 L) (1, -3, 0, 0) 12 L) (1, -3, 1, 0) 4 (N (N L (1, -3, 2, 0)
  5 L) (1, -2, 0, 0) 4 L)) (1, -2, 1, 0) 4 (N (N (N L (1, -2, 2, 0) 6 L) (1, -1, -1, 0) 4 L) (1, -1, 0, 0) 3
  (N L (1, -1, 1, 0) 4 L)))) (1, 0, -2, 0) 6 (N (N (N (N (N L (1, 0, -1, 0) 1 L) (1, 0, 0, 0) 3 L)
  (1, 0, 1, 0) 8 (N (N L (1, 1, -3, 0) 11 L) (1, 1, -2, 0) 3 L)) (1, 1, -1, 0) 2 (N (N (N L (1, 1, 0, 0) 5 L)
  (1, 2, -3, 0) 6 L) (1, 2, -2, 0) 3 (N L (1, 2, -1, 0) 5 L))) (1, 3, -3, 0) 4 (N (N (N (N L (1, 3, -2, 0) 5
  L) (1, 4, -2, 0) 10 L) (2, -3, 0, 0) 7 (N (N L (2, -3, 1, 0) 5 L) (2, -2, -1, 0) 7 L)) (2, -2, 0, 0) 4 (N
  (N (N L (2, -2, 1, 0) 5 L) (2, -2, 2, 0) 11 L) (2, -1, -2, 0) 9 (N L (2, -1, -1, 0) 4 L))))) (2, -1, 0, 0)
  4 (N (N (N (N (N (N L (2, -1, 1, 0) 8 L) (2, 0, -2, 0) 4 L) (2, 0, -1, 0) 3 (N (N L (2, 0, 0, 0) 5 L)
  (2, 1, -3, 0) 6 L)) (2, 1, -2, 0) 2 (N (N (N L (2, 1, -1, 0) 5 L) (2, 2, -4, 0) 7 L) (2, 2, -3, 0) 3 (N (N
  L (2, 2, -2, 0) 5 L) (2, 2, -1, 0) 10 L))) (2, 3, -3, 0) 5 (N (N (N (N L (2, 3, -2, 0) 7 L) (3, -3, -1, 0)
  9 L) (3, -2, -1, 0) 5 (N (N L (3, -2, 0, 0) 5 L) (3, -2, 1, 0) 8 L)) (3, -1, -2, 0) 5 (N (N (N L
  (3, -1, -1, 0) 4 L) (3, -1, 0, 0) 5 L) (3, 0, -3, 0) 6 (N L (3, 0, -2, 0) 4 L)))) (3, 0, -1, 0) 5 (N (N (N
  (N (N L (3, 0, 0, 0) 13 L) (3, 1, -4, 0) 9 L) (3, 1, -3, 0) 4 (N (N L (3, 1, -2, 0) 5 L) (3, 1, -1, 0) 8
  L)) (3, 2, -4, 0) 6 (N (N (N L (3, 2, -3, 0) 5 L) (3, 2, -2, 0) 6 L) (3, 3, -3, 0) 6 (N L (4, -1, -3, 0) 9
  L))) (4, -1, -2, 0) 5 (N (N (N (N L (4, -1, -1, 0) 5 L) (4, -1, 0, 0) 9 L) (4, 0, -3, 0) 5 (N (N L
  (4, 0, -2, 0) 5 L) (4, 0, -1, 0) 8 L)) (4, 1, -3, 0) 5 (N (N (N L (4, 1, -2, 0) 6 L) (4, 2, -3, 0) 6 L)
  (4, 3, -3, 0) 10 (N L (5, 1, -2, 0) 10 L)))))))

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
    thNum ^ n * ut.wt 0 ≤ thDen ^ n * (uMax * ZnOf (X ^ 3 - X - 1 : ℤ[X]) (depthMax + n)) := by
  rw [f_eq]
  exact ZnOf_cubic_lower c ut dt thNum thDen uMax depthMax fires_ok n

/-- The same with the weights cancelled (`u(0) = uMax`): `θⁿ ≤ Z_(13+n)(f)`, in `ℕ`. -/
theorem theta_pow_le (n : ℕ) : thNum ^ n ≤ thDen ^ n * ZnOf (X ^ 3 - X - 1 : ℤ[X]) (depthMax + n) := by
  have h := Zn_lower n
  rw [u0_eq] at h
  have h' : thNum ^ n * uMax ≤ (thDen ^ n * ZnOf (X ^ 3 - X - 1 : ℤ[X]) (depthMax + n)) * uMax :=
    le_of_le_of_eq h (by ring)
  exact Nat.le_of_mul_le_mul_right h' consts_pos.1

/-! ### Which root: the positive root is unique, and bracketed, in ANY linearly ordered field -/

section
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- `(y − x)·S(x, y) = x^3·f(y) − y^3·f(x)`, with `S` a sum of monomials with coefficient `+1`
(`f = X^3 − g`, `g` with coefficients in `{0, 1}`: one sign change). -/
theorem key_id (x y : K) :
    (y - x) * (y ^ 2 + x * y + x ^ 2 + x * y ^ 2 + x ^ 2 * y) = x ^ 3 * (y ^ 3 - y - 1) - y ^ 3 * (x ^ 3 - x - 1) := by
  ring

/-- Two positive roots of `f` are equal. -/
theorem pos_root_unique (x y : K) (hx : 0 < x) (hy : 0 < y)
    (fx : x ^ 3 - x - 1 = 0) (fy : y ^ 3 - y - 1 = 0) : x = y := by
  have hS : 0 < y ^ 2 + x * y + x ^ 2 + x * y ^ 2 + x ^ 2 * y := by positivity
  have key : (y - x) * (y ^ 2 + x * y + x ^ 2 + x * y ^ 2 + x ^ 2 * y) = 0 := by
    linear_combination x ^ 3 * fy - y ^ 3 * fx
  rcases mul_eq_zero.mp key with h | h
  · linarith
  · linarith

/-- Every positive root is at least `13247179572/10000000000` (`f` is negative there). -/
theorem root_ge (β : K) (hβ : 0 < β) (hroot : β ^ 3 - β - 1 = 0) : (13247179572 : K) ≤ 10000000000 * β := by
  by_contra hcon
  have hlt : (10000000000 : K) * β < 13247179572 := not_le.mp hcon
  obtain ⟨p, hp⟩ : ∃ p : K, p = 13247179572 / 10000000000 := ⟨_, rfl⟩
  have hpβ : β < p := by
    rw [hp, lt_div_iff₀ (by norm_num)]
    linarith
  have hp0 : 0 < p := lt_trans hβ hpβ
  have hS : 0 < p ^ 2 + β * p + β ^ 2 + β * p ^ 2 + β ^ 2 * p := by positivity
  have hF : p ^ 3 - p - 1 < 0 := by
    rw [hp]
    norm_num
  have key : (p - β) * (p ^ 2 + β * p + β ^ 2 + β * p ^ 2 + β ^ 2 * p) = β ^ 3 * (p ^ 3 - p - 1) := by
    linear_combination (-(p ^ 3)) * hroot
  have h1 : 0 < (p - β) * (p ^ 2 + β * p + β ^ 2 + β * p ^ 2 + β ^ 2 * p) := mul_pos (sub_pos.2 hpβ) hS
  have h2 : β ^ 3 * (p ^ 3 - p - 1) < 0 := mul_neg_of_pos_of_neg (pow_pos hβ 3) hF
  linarith

/-- Every positive root is at most `13247179573/10000000000` (`f` is positive there). -/
theorem root_le (β : K) (hβ : 0 < β) (hroot : β ^ 3 - β - 1 = 0) : 10000000000 * β ≤ (13247179573 : K) := by
  by_contra hcon
  have hlt : (13247179573 : K) < 10000000000 * β := not_le.mp hcon
  obtain ⟨p, hp⟩ : ∃ p : K, p = 13247179573 / 10000000000 := ⟨_, rfl⟩
  have hpβ : p < β := by
    rw [hp, div_lt_iff₀ (by norm_num)]
    linarith
  have hp0 : 0 < p := by
    rw [hp]
    norm_num
  have hS : 0 < β ^ 2 + p * β + p ^ 2 + p * β ^ 2 + p ^ 2 * β := by positivity
  have hF : 0 < p ^ 3 - p - 1 := by
    rw [hp]
    norm_num
  have key : (β - p) * (β ^ 2 + p * β + p ^ 2 + p * β ^ 2 + p ^ 2 * β) = -(β ^ 3 * (p ^ 3 - p - 1)) := by
    linear_combination (p ^ 3) * hroot
  have h1 : 0 < (β - p) * (β ^ 2 + p * β + p ^ 2 + p * β ^ 2 + p ^ 2 * β) := mul_pos (sub_pos.2 hpβ) hS
  have h2 : 0 < β ^ 3 * (p ^ 3 - p - 1) := mul_pos (pow_pos hβ 3) hF
  linarith

/-- The bracket of the positive root, in any linearly ordered field (no completeness used). -/
theorem pos_root_bracket (β : K) (hβ : 0 < β) (hroot : β ^ 3 - β - 1 = 0) :
    (13247179572 : K) ≤ 10000000000 * β ∧ 10000000000 * β ≤ (13247179573 : K) :=
  ⟨root_ge β hβ hroot, root_le β hβ hroot⟩

theorem root_ge_cast (β : K) (hβ : 0 < β) (hroot : β ^ 3 - β - 1 = 0) :
    ((betaNum : ℕ) : K) ≤ ((betaDen : ℕ) : K) * β := by
  show ((13247179572 : ℕ) : K) ≤ ((10000000000 : ℕ) : K) * β
  push_cast
  exact root_ge β hβ hroot

end

/-! ### The row -/

/-- `m = 4·thDen·betaDen` and `e = thNum·betaNum − m > 0`: the margin is `θ·(P/Qd)/4 = 1 + e/m`. -/
def mB : ℕ := 400000000000000000000
def eB : ℕ := 1111108675134872

/-- The LINEAR inequality (Bernoulli route), by the kernel:
`(4·Qd)^D·uMax·m < (m + N·e)·(u(0)·P^D)` at `N = 624422559662`. -/
theorem lin_ok : 0 < mB ∧ mB = 4 * thDen * betaDen ∧ thNum * betaNum = mB + eB
    ∧ (4 * betaDen) ^ depthMax * uMax * mB < (mB + nSteps * eB) * (ut.wt 0 * betaNum ^ depthMax) := by
  decide +kernel

/-- The power inequality, from the linear one by Bernoulli (`pow_ineq_of_linear`); the powers are NOT evaluated. -/
theorem hN : (4 * betaDen) ^ (depthMax + nSteps) * (thDen ^ nSteps * uMax)
    < thNum ^ nSteps * ut.wt 0 * betaNum ^ (depthMax + nSteps) :=
  pow_ineq_of_linear thNum thDen uMax (ut.wt 0) depthMax betaNum betaDen nSteps mB eB
    lin_ok.1 lin_ok.2.1 lin_ok.2.2.1 lin_ok.2.2.2

theorem n0_eq : depthMax + nSteps = 624422559675 := by decide +kernel

/-- THE ROW, at an explicit `n`.  For every positive root `β` of `f = X ^ 3 - X - 1` in a linearly ordered field,
`(4/β)^n < Zₙ(f)` at `n = 624422559675`.  `N = 624422559662` is the least `N` for which the LINEAR (Bernoulli) inequality `lin_ok` holds with these constants (Python); it is far from the least `n` at which the test fires. -/
theorem fires_at {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (β : K) (hβ : 0 < β) (hroot : β ^ 3 - β - 1 = 0) :
    (4 / β) ^ 624422559675 < ((ZnOf (X ^ 3 - X - 1 : ℤ[X]) 624422559675 : ℕ) : K) := by
  have h := ZnOf_fires_at (X ^ 3 - X - 1 : ℤ[X]) thNum thDen uMax (ut.wt 0) depthMax betaNum betaDen nSteps
    Zn_lower consts_pos.2.1 hN β hβ (root_ge_cast β hβ hroot)
  rwa [n0_eq] at h

/-- THE ROW.  For every positive root `β` of `f = X ^ 3 - X - 1` in a linearly ordered field, THE TEST FIRES:
there is `n ≥ 1` with `(4/β)ⁿ < Zₙ(f)`. -/
theorem fires {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (β : K) (hβ : 0 < β) (hroot : β ^ 3 - β - 1 = 0) :
    ∃ n : ℕ, 1 ≤ n ∧ (4 / β) ^ n < ((ZnOf (X ^ 3 - X - 1 : ℤ[X]) n : ℕ) : K) :=
  ⟨624422559675, by norm_num, fires_at β hβ hroot⟩

/-- The same with `ZnOf` written out: the statement does not depend on where the definition lives. -/
theorem fires_unfolded {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (β : K) (hβ : 0 < β) (hroot : β ^ 3 - β - 1 = 0) :
    ∃ n : ℕ, 1 ≤ n ∧ (4 / β) ^ n
      < ((Nat.card {w : (Fin n → Fin 2) × (Fin n → Fin 2) //
          (X ^ 3 - X - 1 : ℤ[X]) ∣
            ∑ k : Fin n, C (((w.1 k : ℕ) : ℤ) - ((w.2 k : ℕ) : ℤ)) * X ^ (k : ℕ)} : ℕ) : K) :=
  fires β hβ hroot

/-! ### The hypotheses are not empty -/

/-- A positive real root exists, in the stated bracket (intermediate value theorem). -/
theorem exists_pos_root : ∃ β : ℝ, (13247179572 : ℝ) ≤ 10000000000 * β ∧ 10000000000 * β ≤ 13247179573
    ∧ β ^ 3 - β - 1 = 0 := by
  have hcont : ContinuousOn (fun x : ℝ => x ^ 3 - x - 1)
      (Set.Icc (13247179572 / 10000000000) (13247179573 / 10000000000)) := by fun_prop
  have h := intermediate_value_Icc
    (show (13247179572 / 10000000000 : ℝ) ≤ 13247179573 / 10000000000 by norm_num) hcont
  have hmem : (0 : ℝ) ∈ Set.Icc
      ((fun x : ℝ => x ^ 3 - x - 1) (13247179572 / 10000000000))
      ((fun x : ℝ => x ^ 3 - x - 1) (13247179573 / 10000000000)) := by
    refine ⟨?_, ?_⟩ <;> norm_num
  obtain ⟨s, hs, hs0⟩ := h hmem
  have hl := hs.1
  have hh := hs.2
  exact ⟨s, by linarith, by linarith, hs0⟩

theorem fires_real_instance : ∃ β : ℝ, 0 < β ∧ β ^ 3 - β - 1 = 0 ∧
    ∃ n : ℕ, 1 ≤ n ∧ (4 / β) ^ n < ((ZnOf (X ^ 3 - X - 1 : ℤ[X]) n : ℕ) : ℝ) := by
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
theorem Zn_small : ZnOf (X ^ 3 - X - 1 : ℤ[X]) 1 = 2 ∧ ZnOf (X ^ 3 - X - 1 : ℤ[X]) 2 = 4 ∧ ZnOf (X ^ 3 - X - 1 : ℤ[X]) 3 = 8
    ∧ ZnOf (X ^ 3 - X - 1 : ℤ[X]) 4 = 20 := by
  rw [f_eq]
  refine ⟨ZnOf_cubic_of_le_three c 1 (by norm_num), ZnOf_cubic_of_le_three c 2 (by norm_num), ZnOf_cubic_of_le_three c 3 (by norm_num), ?_⟩
  rw [ZnOf_cubic_four]
  exact count_four

/-! ### Controls -/

/-- Control: the conclusion is not automatic.  At `n = 1` the test does NOT fire: `Z₁ = 2 ≤ 4/β`. -/
theorem not_at_one {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (β : K) (hβ : 0 < β) (hroot : β ^ 3 - β - 1 = 0) :
    ¬ (4 / β) ^ 1 < ((ZnOf (X ^ 3 - X - 1 : ℤ[X]) 1 : ℕ) : K) := by
  have h1 : ((ZnOf (X ^ 3 - X - 1 : ℤ[X]) 1 : ℕ) : K) = 2 := by
    rw [Zn_small.1]
    norm_num
  have h2 := root_le β hβ hroot
  rw [pow_one, h1, not_lt, le_div_iff₀ hβ]
  linarith

/-- Sizes: 179 states in each tree, and 399 (state, digit) pairs whose successor is again a listed state
(the builder's edge count). -/
theorem sizes : ut.size = 179 ∧ dt.size = 179
    ∧ (ut.keys.map fun s =>
        (([0, 1, -1] : List ℤ).filter fun d => ut.has (step3 c s d)).length).sum = 399 := by
  decide +kernel

/-- Control: with `thNum` raised by one unit (to `30195190527`) the certificate is REJECTED, so the weight
inequality is really checked and `θ` cannot be raised at this vector. -/
theorem cert_fails_above : firesOKT (step3 c) ut dt 30195190527 thDen uMax depthMax = false := by
  decide +kernel

/-- Control: without the depth tree the certificate is REJECTED (reachability is really used). -/
theorem cert_fails_without_depth :
    firesOKT (step3 c) ut STree.leaf thNum thDen uMax depthMax = false := by decide +kernel

end CoincidenceCount.Pisot5
