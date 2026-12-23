import Canon.Other.Proofs.Lemmas.StableHomotopy.CellWedgeGroups

/-!
# Testing a character against the loops of a spectrum

A character of the zeroth stable homotopy of a spectrum gives, for each loop, a character of the
zeroth stable homotopy of the sphere with one cell that the loop maps out of. A map between
spectra with compatible characters is a stable equivalence when every character of such a sphere
comes from a loop of the source and these tests detect the classes of both spectra.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval Topology
open CategoryTheory Topology.Homotopy

namespace Spectrum

/-- The sphere with one cell of dimension `m` that begins at level `n`. -/
abbrev oneCell (n m : ℕ) : Spectrum :=
  cellWedge (fun _ : Unit => n) (fun _ => m)

variable {D : Type} [AddCommGroup D] {E F : Spectrum}

/-- The map out of a sphere with one cell given by a loop. -/
def loopCellMap {n m : ℕ} (f : Ω^ (Fin m) (E.space n) (E.base n)) : oneCell n m ⟶ E :=
  CellWedge.cellDesc fun _ => f

/-- The test of a character on a loop: its composite with the map given by the loop. -/
def loopTest (θ : E.StableHomotopyGroup 0 →+ D) {n m : ℕ}
    (f : Ω^ (Fin m) (E.space n) (E.base n)) : (oneCell n m).StableHomotopyGroup 0 →+ D :=
  θ.comp (stableHomotopyHom (loopCellMap f) 0)

/-- Every character of every sphere with one cell is the test of some loop. -/
def HasAllTests (θ : E.StableHomotopyGroup 0 →+ D) : Prop :=
  ∀ (n m : ℕ) (χ : (oneCell n m).StableHomotopyGroup 0 →+ D), ∃ f, loopTest θ f = χ

/-- A loop with zero test has zero class. -/
def TestsDetect (θ : E.StableHomotopyGroup 0 →+ D) : Prop :=
  ∀ (k : ℤ) (n m : ℕ) (h : (m : ℤ) = n + k) (f : Ω^ (Fin m) (E.space n) (E.base n)),
    loopTest θ f = 0 → StableHomotopyGroup.mk (⟨n, m, h, f⟩ : E.Representative k) = 0

theorem loopCellMap_comp (φ : E ⟶ F) {n m : ℕ} (f : Ω^ (Fin m) (E.space n) (E.base n)) :
    loopCellMap f ≫ φ = loopCellMap (mapLoop φ f) :=
  CellWedge.hom_ext fun _ => rfl

/-- The test of the image of a loop is the test of the loop by the composite character. -/
theorem loopTest_mapLoop (θ : F.StableHomotopyGroup 0 →+ D) (φ : E ⟶ F) {n m : ℕ}
    (f : Ω^ (Fin m) (E.space n) (E.base n)) :
    loopTest θ (mapLoop φ f) = loopTest (θ.comp (stableHomotopyHom φ 0)) f :=
  AddMonoidHom.ext fun c => congrArg θ <| by
    show stableHomotopyMap (loopCellMap (mapLoop φ f)) 0 c =
      stableHomotopyMap φ 0 (stableHomotopyMap (loopCellMap f) 0 c)
    rw [← loopCellMap_comp, stableHomotopyMap_comp]
    rfl

/-- The test of a constant loop is zero. -/
theorem loopTest_const (θ : E.StableHomotopyGroup 0 →+ D) {n m : ℕ} :
    loopTest θ (GenLoop.const : Ω^ (Fin m) (E.space n) (E.base n)) = 0 :=
  AddMonoidHom.ext fun c => by
    have e : loopCellMap (GenLoop.const : Ω^ (Fin m) (E.space n) (E.base n)) =
        trivialMap (oneCell n m) E := CellWedge.hom_ext fun _ => rfl
    show θ (stableHomotopyMap (loopCellMap _) 0 c) = 0
    rw [e, stableHomotopyMap_trivialMap, map_zero]

/-- Homotopic loops have one test. -/
theorem loopTest_homotopic (θ : E.StableHomotopyGroup 0 →+ D) {n m : ℕ}
    {f g : Ω^ (Fin m) (E.space n) (E.base n)} (h : GenLoop.Homotopic f g) :
    loopTest θ f = loopTest θ g :=
  AddMonoidHom.ext fun c => congrArg θ <| congrFun
    (CellWedge.stableHomotopyMap_congr (φ := loopCellMap f) (ψ := loopCellMap g)
      (fun _ j => homotopic_suspendLoopIter h j) 0) c

/-- The test of a concatenation is the sum of the tests. -/
theorem loopTest_transAt (θ : E.StableHomotopyGroup 0 →+ D) {n m : ℕ} (i : Fin m)
    (f g : Ω^ (Fin m) (E.space n) (E.base n)) :
    loopTest θ (GenLoop.transAt i f g) = loopTest θ f + loopTest θ g :=
  AddMonoidHom.ext fun c => (congrArg θ
    (CellWedge.stableHomotopyMap_cellDesc_transAt (fun _ => i) (fun _ => f) (fun _ => g) c)).trans
    (map_add θ _ _)

/-- A character that is compatible with one having all tests has all tests. -/
theorem HasAllTests.map {θ : E.StableHomotopyGroup 0 →+ D} {θ' : F.StableHomotopyGroup 0 →+ D}
    (φ : E ⟶ F) (hφ : θ'.comp (stableHomotopyHom φ 0) = θ) (h : HasAllTests θ) :
    HasAllTests θ' := fun n m χ => by
  obtain ⟨f, rfl⟩ := h n m χ
  exact ⟨mapLoop φ f, by rw [loopTest_mapLoop, hφ]⟩

/-- A map with compatible characters, from a spectrum with all tests whose classes the tests
detect to one whose classes they detect, is a stable equivalence. -/
theorem stableEquivalences_of_tests {θ : E.StableHomotopyGroup 0 →+ D}
    {θ' : F.StableHomotopyGroup 0 →+ D} (φ : E ⟶ F) (hφ : θ'.comp (stableHomotopyHom φ 0) = θ)
    (ha : HasAllTests θ) (hd : TestsDetect θ) (hd' : TestsDetect θ') :
    stableEquivalences φ := fun k => by
  refine ⟨(injective_iff_map_eq_zero (stableHomotopyHom φ k)).2 fun c hc => ?_, fun c => ?_⟩
  · induction c using Quot.ind with
    | mk a =>
      obtain ⟨j, hj⟩ : IsEventuallyNull (a.map φ) :=
        (congrArg isNullClass hc).mpr ⟨0, GenLoop.Homotopic.refl _⟩
      rw [← Representative.map_suspendIter] at hj
      refine (StableHomotopyGroup.mk_suspendIter j a).symm.trans ?_
      generalize a.suspendIter j = b at hj ⊢
      obtain ⟨n, m, h, f⟩ := b
      refine hd k n m h f ?_
      rw [← hφ, ← loopTest_mapLoop]
      exact (loopTest_homotopic θ' hj).trans (loopTest_const θ')
  · obtain ⟨N₀, hN⟩ := exists_rep_at (-c)
    let N := N₀ + (1 - k).toNat
    have h : ((((N : ℤ) + k - 1).toNat + 1 : ℕ) : ℤ) = N + k := by omega
    obtain ⟨g, hg⟩ := hN N _ h (Nat.le_add_right _ _)
    obtain ⟨f, hf⟩ := ha _ _ (-loopTest θ' g)
    refine ⟨.mk ⟨N, _, h, f⟩, ?_⟩
    have e : loopTest θ' (GenLoop.transAt 0 (mapLoop φ f) g) = 0 := by
      rw [loopTest_transAt, loopTest_mapLoop, hφ, hf, neg_add_cancel]
    have e' := (mk_add_mk h (mapLoop φ f) g).trans (hd' k N _ h _ e)
    rw [hg, ← sub_eq_add_neg, sub_eq_zero] at e'
    exact e'

end Spectrum

end StableHomotopy

end Canon

end
