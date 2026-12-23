/-
The Verlinde bundles over Teichmüller space are projectively flat and detect maps of the moduli space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Assembly.Proofs.Coprime
import Canon.Lemmas.FurtherTheory.Faithful.Assembly.Proofs.GenusTwo
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Maximum.Proofs.HasSlowMaxima
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Maximum.Proofs.DetectsMaps

/-!
# The Verlinde bundles in the cases of Andersen's theorems

For coprime rank and degree the moduli space is a closed Kähler manifold, and for
`(g, n, d) = (2, 2, 0)` it is a projective space with homogeneous coordinates that depend smoothly
on the point of Teichmüller space.  In both cases the line bundle is ample, the Verlinde bundles are
projectively flat and their flat sections detect the maps of the moduli space.

## Main results

* `FurtherTheory.Faithful.exists_isAmple`: an ample line bundle exists.
* `FurtherTheory.Faithful.hasFlatVerlindeBundles`: the Verlinde bundles are projectively flat.
* `FurtherTheory.Faithful.detectsMaps_of_coprime_or`: their flat sections detect maps.
-/

open FlatConnection

noncomputable section

namespace FurtherTheory.Faithful

open QuantumRep.SUn

variable {g n : ℕ} {d : ZMod n}

/-- **Some prequantised moduli space is ample**, for coprime rank and degree and for
`(g, n, d) = (2, 2, 0)`. -/
theorem exists_isAmple (hg : 2 ≤ g) (hn : 2 ≤ n)
    (hd : Nat.Coprime d.val n ∨ (g = 2 ∧ n = 2 ∧ d = 0)) :
    ∃ Q : QuantumModuli g n d, Q.IsAmple := by
  rcases hd with hd | ⟨rfl, rfl, rfl⟩
  · exact exists_isAmple_of_coprime hg (two_pos.trans_le hn) hd
  · obtain ⟨Q⟩ := nonempty_quantumModuli le_rfl two_pos (0 : ZMod 2)
    exact ⟨Q, isAmple_genusTwo Q⟩

/-- **The Verlinde bundles are projectively flat**, for coprime rank and degree and for
`(g, n, d) = (2, 2, 0)`. -/
theorem hasFlatVerlindeBundles (hd : Nat.Coprime d.val n ∨ (g = 2 ∧ n = 2 ∧ d = 0))
    (Q : QuantumModuli g n d) : HasFlatVerlindeBundles Q := by
  rcases hd with hd | ⟨rfl, rfl, rfl⟩
  exacts [hasFlatVerlindeBundles_of_coprime hd, hasFlatVerlindeBundles_genusTwo Q]

/-- **The quantum representations detect the maps of the moduli space of genus two**, rank two and
degree zero. -/
theorem detectsMaps_genusTwo (Q : QuantumModuli 2 2 0) : DetectsMaps Q := by
  obtain ⟨N, ⟨C⟩⟩ := exists_teichmullerCoordinates Q.two_le_genus
  exact (hasSlowMaxima Q C).detectsMaps (hasFlatVerlindeBundles_genusTwo Q)
    (hasProjectiveFrames_genusTwo Q).nonempty nonempty_bundleLift_isTwist_genusTwo

/-- **The quantum representations detect the maps of the moduli space**, for coprime rank and degree
and for `(g, n, d) = (2, 2, 0)`. -/
theorem detectsMaps_of_coprime_or (hd : Nat.Coprime d.val n ∨ (g = 2 ∧ n = 2 ∧ d = 0))
    (Q : QuantumModuli g n d) : DetectsMaps Q := by
  rcases hd with hd | ⟨rfl, rfl, rfl⟩
  exacts [detectsMaps hd, detectsMaps_genusTwo Q]

end FurtherTheory.Faithful

end
