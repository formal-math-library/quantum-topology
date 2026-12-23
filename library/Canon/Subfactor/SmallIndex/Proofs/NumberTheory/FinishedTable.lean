import Canon.Lemmas.SmallIndexSubfactors.Completeness.FinishedStates
import Canon.Subfactor.SmallIndex.Proofs.NumberTheory.FinishedDead

/-!
# The finished states between four and five and their open translates

The families leave a few translates of the finished states open. For each of them, except those
with the graphs of Haagerup, of the extended Haagerup subfactor and of Asaeda and Haagerup, a
certificate shows that a squared weight is no algebraic integer or that the even sum is no
d-number.

## Main definitions

* `SmallIndexSubfactors.finishedKills`: the certificates of single translates.
* `SmallIndexSubfactors.finishedEntries`: the table of finished states.

## Main results

* `SmallIndexSubfactors.check_of_mem_finishedEntries`: its families pass their check.
-/

open SmallIndexSubfactors.Enumeration

namespace SmallIndexSubfactors

/-- The certificates of single translates, with the length of the chain. -/
def finishedKills : List (ℕ × FinishedCertificate) :=
  [(2, { base := 0
         y := [[0, -4, 0, 1], [-3, 0, 1], [0, 1], [1], [1], [1]]
         e := 0
         cofactor := [1]
         f := [3, -5, 1]
         D := 3
         g := [-1, 2]
         q := [1, 0, 7, 0, -2]
         u := [0, -2, 0, 1]
         v := [1, 0, -1]
         r := 3
         p := 5
         h := [1, -8, 3]
         hq := [12]
         integrality := true
         index := 3 }),
   (2, { base := 0
         y := [[2, 0, -5, 0, 1], [0, -4, 0, 1], [-2, 0, 1], [0, 1], [0, 1], [2]]
         e := 1
         cofactor := [1]
         f := [6, -6, 1]
         D := 2
         g := [-6, 5]
         q := [4, 0, -19, 0, 26, 0, -5]
         u := [-2, 0, 1]
         v := [1, 0, -1]
         r := 2
         p := 7
         h := [3, -18, 2]
         hq := [50]
         integrality := true
         index := 3 }),
   (2, { base := 0
         y := [[-1, 0, 7, 0, -6, 0, 1], [0, 4, 0, -5, 0, 1], [1, 0, -3, 0, 1], [0, -1, 0, 1],
               [0, -2, 0, 1], [-1, 0, 1], [-1, 0, 1], [0, 0, 1], [0, 1], [0, 1], [1]]
         e := 1
         cofactor := [1]
         f := [-5, 12, -7, 1]
         D := 25
         g := [20, -43, 21]
         q := [4, 0, -60, 0, 229, 0, -298, 0, 148, 0, -21]
         u := [10, 0, -11, 0, 2]
         v := [-3, 0, 9, 0, -2]
         r := 5
         p := 2
         h := [-5, 107, -284, 25]
         hq := [276125, -946575, 198450, 231525]
         integrality := true
         index := 3 }),
   (4, { base := 0
         y := [[1, 0, -12, 0, 18, 0, -8, 0, 1], [0, -5, 0, 12, 0, -7, 0, 1],
               [-1, 0, 7, 0, -6, 0, 1], [0, 4, 0, -5, 0, 1], [1, 0, -3, 0, 1], [0, -1, 0, 1],
               [0, -2, 0, 1], [-1, 0, 1], [-1, 0, 1], [0, 0, 1], [0, 1], [0, 1], [1]]
         e := 1
         cofactor := [1, -3, 1]
         f := [6, -6, 1]
         D := 1
         g := [-48, 42]
         q := [9, 0, -198, 0, 1451, 0, -3450, 0, 3683, 0, -1918, 0, 469, 0, -42]
         u := [1]
         v := [0, 0, 2, 0, -1]
         r := 1
         p := 5
         h := [792, -156, 1]
         hq := [1764]
         integrality := false
         index := 1 }),
   (3, { base := 0
         y := [[3, 0, -5, 0, 1], [0, -4, 0, 1], [-3, 0, 1], [0, 1], [1], [1], [1]]
         e := 1
         cofactor := [1]
         f := [7, -6, 1]
         D := 1
         g := [-14, 10]
         q := [21, 0, -60, 0, 55, 0, -10]
         u := [-2, 0, 1]
         v := [1, 0, -1]
         r := 1
         p := 3
         h := [56, -32, 1]
         hq := [100]
         integrality := false
         index := 1 }),
   (3, { base := 0
         y := [[0, 6, 0, -6, 0, 1], [2, 0, -5, 0, 1], [0, -4, 0, 1], [-2, 0, 1], [0, 1], [0, 1],
               [2]]
         e := 0
         cofactor := [-2, 1]
         f := [1, -5, 1]
         D := 1
         g := [-1, 13]
         q := [0, 0, 90, 0, -170, 0, 93, 0, -13]
         u := [0, 1]
         v := [1, 0, -1]
         r := 1
         p := 2
         h := [105, -63, 1]
         hq := [169]
         integrality := false
         index := 1 }),
   (3, { base := 0
         y := [[-4, 0, 12, 0, -7, 0, 1], [0, 7, 0, -6, 0, 1], [4, 0, -5, 0, 1], [0, -3, 0, 1],
               [-2, 0, 1], [-2, 0, 1], [0, 1], [0, 1], [2]]
         e := 1
         cofactor := [-1, 1]
         f := [11, -7, 1]
         D := 1
         g := [-55, 25]
         q := [84, 0, -476, 0, 929, 0, -717, 0, 231, 0, -25]
         u := [-3, 0, 1]
         v := [-1, 0, 3, 0, -1]
         r := 1
         p := 2
         h := [275, -65, 1]
         hq := [625]
         integrality := false
         index := 1 }),
   (3, { base := 0
         y := [[7, 0, -25, 0, 25, 0, -9, 0, 1], [0, -12, 0, 18, 0, -8, 0, 1],
               [-7, 0, 13, 0, -7, 0, 1], [0, 5, 0, -5, 0, 1], [2, 0, -3, 0, 1], [5, 0, -5, 0, 1],
               [0, -2, 0, 1], [0, -1, 0, 1], [-1, 0, 1], [-1, 0, 1], [-2, 0, 1]]
         e := 1
         cofactor := [-1, 1]
         f := [-19, 24, -9, 1]
         D := 1
         g := [57, -51, 12]
         q := [140, 0, -973, 0, 2532, 0, -3216, 0, 2202, 0, -827, 0, 159, 0, -12]
         u := [11, 0, -7, 0, 1]
         v := [4, 0, -12, 0, 7, 0, -1]
         r := 1
         p := 2
         h := [-4617, 1377, -108, 1]
         hq := [4833, 2916, -6480, 1728]
         integrality := false
         index := 1 }),
   (3, { base := 0
         y := [[-4, 0, 12, 0, -7, 0, 1], [0, 7, 0, -6, 0, 1], [4, 0, -5, 0, 1], [0, -3, 0, 1],
               [-1, 0, 1], [-3, 0, 1], [0, 1], [0, 1], [1], [1]]
         e := 1
         cofactor := [-1, 1]
         f := [11, -7, 1]
         D := 1
         g := [-55, 25]
         q := [84, 0, -476, 0, 929, 0, -717, 0, 231, 0, -25]
         u := [-3, 0, 1]
         v := [-1, 0, 3, 0, -1]
         r := 1
         p := 2
         h := [275, -65, 1]
         hq := [625]
         integrality := false
         index := 1 }),
   (3, { base := 0
         y := [[7, 0, -25, 0, 25, 0, -9, 0, 1], [0, -12, 0, 18, 0, -8, 0, 1],
               [-7, 0, 13, 0, -7, 0, 1], [0, 5, 0, -5, 0, 1], [2, 0, -3, 0, 1], [5, 0, -5, 0, 1],
               [0, -1, 0, 1], [0, -2, 0, 1], [-2, 0, 1], [-1, 0, 1], [-1, 0, 1]]
         e := 1
         cofactor := [-1, 1]
         f := [-19, 24, -9, 1]
         D := 1
         g := [57, -51, 12]
         q := [140, 0, -973, 0, 2532, 0, -3216, 0, 2202, 0, -827, 0, 159, 0, -12]
         u := [11, 0, -7, 0, 1]
         v := [4, 0, -12, 0, 7, 0, -1]
         r := 1
         p := 2
         h := [-4617, 1377, -108, 1]
         hq := [4833, 2916, -6480, 1728]
         integrality := false
         index := 1 }),
   (5, { base := 0
         y := [[4, 0, -23, 0, 25, 0, -9, 0, 1], [0, -11, 0, 18, 0, -8, 0, 1],
               [-4, 0, 12, 0, -7, 0, 1], [0, 7, 0, -6, 0, 1], [4, 0, -5, 0, 1], [0, -3, 0, 1],
               [-2, 0, 1], [-2, 0, 1], [0, 1], [0, 1], [2]]
         e := 1
         cofactor := [-3, 1]
         f := [-5, 12, -7, 1]
         D := 1
         g := [30, -61, 27]
         q := [84, 0, -1032, 0, 3918, 0, -6073, 0, 4636, 0, -1834, 0, 358, 0, -27]
         u := [-1, 0, 1]
         v := [-1, 0, 3, 0, -1]
         r := 1
         p := 2
         h := [-4225, 2535, -338, 1]
         hq := [41075, -84969, 4374, 19683]
         integrality := false
         index := 1 }),
   (5, { base := 0
         y := [[4, 0, -23, 0, 25, 0, -9, 0, 1], [0, -11, 0, 18, 0, -8, 0, 1],
               [-4, 0, 12, 0, -7, 0, 1], [0, 7, 0, -6, 0, 1], [4, 0, -5, 0, 1], [0, -3, 0, 1],
               [-1, 0, 1], [-3, 0, 1], [0, 1], [0, 1], [1], [1]]
         e := 1
         cofactor := [-3, 1]
         f := [-5, 12, -7, 1]
         D := 1
         g := [30, -61, 27]
         q := [84, 0, -1032, 0, 3918, 0, -6073, 0, 4636, 0, -1834, 0, 358, 0, -27]
         u := [-1, 0, 1]
         v := [-1, 0, 3, 0, -1]
         r := 1
         p := 2
         h := [-4225, 2535, -338, 1]
         hq := [41075, -84969, 4374, 19683]
         integrality := false
         index := 1 }),
   (2, { base := 0
         y := [[2, 0, -5, 0, 1], [0, -4, 0, 1], [-2, 0, 1], [0, 1], [0, 1], [1], [1], [1], [1]]
         e := 1
         cofactor := [1]
         f := [6, -6, 1]
         D := 2
         g := [-6, 5]
         q := [4, 0, -19, 0, 26, 0, -5]
         u := [-2, 0, 1]
         v := [1, 0, -1]
         r := 2
         p := 7
         h := [3, -18, 2]
         hq := [50]
         integrality := true
         index := 3 }),
   (3, { base := 0
         y := [[7, 0, -25, 0, 25, 0, -9, 0, 1], [0, -12, 0, 18, 0, -8, 0, 1],
               [-7, 0, 13, 0, -7, 0, 1], [0, 5, 0, -5, 0, 1], [4, 0, -4, 0, 1], [3, 0, -4, 0, 1],
               [0, -2, 0, 1], [0, -1, 0, 1], [-1, 0, 1], [-3, 0, 2]]
         e := 1
         cofactor := [-1, 1]
         f := [-19, 24, -9, 1]
         D := 1
         g := [57, -51, 12]
         q := [140, 0, -973, 0, 2532, 0, -3216, 0, 2202, 0, -827, 0, 159, 0, -12]
         u := [11, 0, -7, 0, 1]
         v := [4, 0, -12, 0, 7, 0, -1]
         r := 1
         p := 2
         h := [-4617, 1377, -108, 1]
         hq := [4833, 2916, -6480, 1728]
         integrality := false
         index := 1 }),
   (3, { base := 0
         y := [[7, 0, -25, 0, 25, 0, -9, 0, 1], [0, -12, 0, 18, 0, -8, 0, 1],
               [-7, 0, 13, 0, -7, 0, 1], [0, 5, 0, -5, 0, 1], [3, 0, -4, 0, 1], [4, 0, -4, 0, 1],
               [0, -1, 0, 1], [0, -2, 0, 1], [-1, 0, 1], [-3, 0, 2]]
         e := 1
         cofactor := [-1, 1]
         f := [-19, 24, -9, 1]
         D := 1
         g := [57, -51, 12]
         q := [140, 0, -973, 0, 2532, 0, -3216, 0, 2202, 0, -827, 0, 159, 0, -12]
         u := [11, 0, -7, 0, 1]
         v := [4, 0, -12, 0, 7, 0, -1]
         r := 1
         p := 2
         h := [-4617, 1377, -108, 1]
         hq := [4833, 2916, -6480, 1728]
         integrality := false
         index := 1 })]

/-- The table of the finished states. -/
def finishedEntries : List FinishedEntry :=
  (finishedEven ++ finishedOdd).map fun p => ⟨p.1, p.2, finishedKills⟩

/-- The families of the table pass their check. -/
theorem check_of_mem_finishedEntries {e : FinishedEntry} (he : e ∈ finishedEntries) :
    e.cert.family.check = true := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
  exact check_of_mem_finished hp

end SmallIndexSubfactors
