import Canon.PlanarAlgebra.AnnularTL.Compose.Sanity
import Canon.PlanarAlgebra.AnnularTL.Representation
import Canon.Published.PlanarAlgebra.CellModuleMap
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Tests for the universal property of the cell modules

* A vector of weight `t` with rotation eigenvalue `z` that is killed by the diagrams with fewer than
  `t` curves joining the circles gives the only homomorphism from the cell module that takes the
  radial diagram to it. For `t = 0` the vector has to be multiplied by `z + z⁻¹` by a curve around
  the hole.
* For the cell module itself and the class of the radial diagram the map is the identity.
* In the free representation on one generator of weight `0` the map is not a homomorphism.
* The Hilbert representations of the category of all diagrams are the representations by bounded
  operators between Hilbert spaces in which whole turns act trivially and reflected diagrams act as
  adjoints.
-/

namespace Published.PlanarAlgebra.CellModuleMapSanity

open AnnularTL

variable {δ : ℂ} {z : ℂˣ} {t : ℕ}

section General

variable {X : Type*} {size : X → ℕ} (V : AnnularRep size δ) {x : X} (v : V.space x)

/-- The map sends the class of a diagram to the value of the diagram at the vector. -/
theorem cellModuleMap_classOf
    (hv : 0 < size x → V.map (Diagram.rotation (size x) 1) v = (z : ℂ) • v) {y : X}
    (D : CellDiagram (size x) (size y)) :
    cellModuleMap V z v hv y (CellModule.classOf z D) = V.map D.diagram v :=
  (Finsupp.linearCombination_single ℂ (1 : ℂ) D).trans (one_smul ℂ _)

/-- The class of the radial diagram goes to the vector. -/
theorem cellModuleMap_id
    (hv : 0 < size x → V.map (Diagram.rotation (size x) 1) v = (z : ℂ) • v)
    (D : CellDiagram (size x) (size x)) (hD : D.diagram = Diagram.id (size x)) :
    cellModuleMap V z v hv x (CellModule.classOf z D) = v := by
  rw [cellModuleMap_classOf, hD, V.map_id, LinearMap.id_apply]

end General

section Hilbert

universe u

variable {X : Type} {size : X → ℕ} {δ : ℝ}

/-- A Hilbert representation of the category of all diagrams as a representation. -/
def ofHilbertRep (V : HilbertRep size (fun _ _ _ => True) δ) : AnnularRep size δ where
  space := V.space
  map D := V.map ⟨D, trivial⟩
  map_id x := congrArg ContinuousLinearMap.toLinearMap (V.map_id x trivial)
  map_comp E D := congrArg ContinuousLinearMap.toLinearMap
    (V.map_comp ⟨E, trivial⟩ ⟨D, trivial⟩ trivial)

/-- Bounded operators `f D` between Hilbert spaces, for all diagrams `D`, are a Hilbert
representation exactly when they are a representation, diagrams that differ by whole turns act
alike and reflected diagrams act as adjoints. -/
theorem exists_hilbertRep_iff {H : X → Type u} [∀ x, NormedAddCommGroup (H x)]
    [∀ x, InnerProductSpace ℂ (H x)] [∀ x, CompleteSpace (H x)]
    (f : ∀ x y, Diagram (size x) (size y) → (H x →L[ℂ] H y)) :
    (∃ (V : HilbertRep.{u} size (fun _ _ _ => True) δ) (U : ∀ x, V.space x ≃ₗᵢ[ℂ] H x),
        ∀ x y D v, U y (V.map ⟨D, trivial⟩ v) = f x y D (U x v)) ↔
      (∃ (V : AnnularRep.{u} size δ) (U : ∀ x, V.space x ≃ₗ[ℂ] H x),
        ∀ x y D v, U y (V.map D v) = f x y D (U x v)) ∧
      (∀ x y D D', D.LooselyEquivalent D' → f x y D = f x y D') ∧
      ∀ x y D v w, inner ℂ (f x y D v) w = inner ℂ v (f y x D.adjoint w) := by
  constructor
  · rintro ⟨V, U, h⟩
    refine ⟨⟨ofHilbertRep V, fun x => (U x).toLinearEquiv, h⟩, fun x y D D' hD => ?_,
      fun x y D v w => ?_⟩
    · ext v
      obtain ⟨v, rfl⟩ := (U x).surjective v
      rw [← h, ← h, V.map_eq_of_looselyEquivalent ⟨D, trivial⟩ ⟨D', trivial⟩ hD]
    · obtain ⟨v, rfl⟩ := (U x).surjective v
      obtain ⟨w, rfl⟩ := (U y).surjective w
      rw [← h, ← h, (U y).inner_map_map, (U x).inner_map_map]
      exact V.inner_map ⟨D, trivial⟩ trivial v w
  · rintro ⟨⟨V, U, h⟩, h1, h2⟩
    refine ⟨{ space := H
              map := fun D => f _ _ D.1
              map_eq_of_looselyEquivalent := fun D D' hD => h1 _ _ D.1 D'.1 hD
              map_id := fun x _ => ?_
              map_comp := fun {x y z} E D _ => ?_
              inner_map := fun D _ => h2 _ _ D.1 }, fun x => .refl ℂ (H x), fun _ _ _ _ => rfl⟩
    · ext v
      obtain ⟨v, rfl⟩ := (U x).surjective v
      exact (h x x _ v).symm.trans (congrArg (U x) (LinearMap.congr_fun (V.map_id x) v))
    · ext v
      obtain ⟨v, rfl⟩ := (U x).surjective v
      have h' := congrArg (U z) (LinearMap.congr_fun (V.map_comp E.1 D.1) v)
      simpa [h] using h'

end Hilbert

/-- A cup and its reflection act together as `δ`: they close up to a circle. -/
theorem map_adjoint_map (V : AnnularRep (fun n : ℕ => n) δ) (D : Diagram 0 2) (h0 : D.loops = 0)
    (h : D.arc (Sum.inr (0, 0)) = Sum.inr (0, 1)) (v : V.space 0) :
    V.map (x := 2) (y := 0) D.adjoint (V.map (x := 0) (y := 2) D v) = δ • v := by
  have h' : D.arc (Sum.inr (0, 1)) = Sum.inr (0, 0) := by rw [← h, D.arc_arc]
  have hD : D = DiagramSanity.cup := by
    refine Diagram.ext (funext fun x => ?_) h0
    rcases x with x | ⟨q, i⟩
    · exact x.2.elim0
    · have t := D.arc_translate q (Sum.inr (0, i))
      fin_cases i
      · simpa [Boundary.translate, Point.translate, h, DiagramSanity.cup] using t
      · simpa [Boundary.translate, Point.translate, h', DiagramSanity.cup] using t
  subst hD
  obtain ⟨hc, hl⟩ := ComposeSanity.circle_bounds_disc
  have hi : DiagramSanity.cup.adjoint.comp DiagramSanity.cup = Diagram.id 0 :=
    Diagram.ext (funext fun x => x.elim (fun y => y.2.elim0) fun y => y.2.elim0) hl
  have h1 := LinearMap.congr_fun (V.map_comp (x := 0) (y := 2) (z := 0) DiagramSanity.cup.adjoint
    DiagramSanity.cup) v
  rw [hc, hi, pow_one] at h1
  exact h1.trans (congrArg (δ • ·) (LinearMap.congr_fun (V.map_id 0) v))

/-- The radial diagram as a spanning diagram. -/
def radial (t : ℕ) : CellDiagram t t :=
  ⟨Diagram.id t, by simp [Diagram.throughCount, Diagram.id], rfl⟩

/-- The cell module as a representation of the category of all diagrams. -/
noncomputable def cellRep (δ : ℂ) (t : ℕ) (z : ℂˣ) : AnnularRep (fun n : ℕ => n) δ where
  space n := CellModule t z n
  map a := CellModule.act δ z a
  map_id _ := CellModule.act_id δ
  map_comp b a := CellModule.act_comp δ b a

/-- A spanning diagram is the value of the diagram at the class of the radial diagram. -/
theorem act_radial {n : ℕ} (D : CellDiagram t n) :
    CellModule.act δ z D.diagram (CellModule.classOf z (radial t)) = CellModule.classOf z D := by
  rw [CellModule.act_classOf, show (radial t).diagram = Diagram.id t from rfl,
    Diagram.circles_id_right, Diagram.comp_id, pow_zero, one_smul, CellModule.value_coe]

/-- The rotation multiplies the class of the radial diagram by `z`. -/
theorem rotation_radial (ht : 0 < t) :
    (cellRep δ t z).map (Diagram.rotation t 1) (CellModule.classOf z (radial t)) =
      (z : ℂ) • CellModule.classOf z (radial t) := by
  refine (CellModule.act_classOf δ z _ (radial t)).trans ?_
  rw [show (radial t).diagram = Diagram.id t from rfl, Diagram.circles_id_right, pow_zero, one_smul,
    Diagram.comp_id, Diagram.rotation, CellModule.value_shiftInner ht]
  exact congrArg (_ • ·) (CellModule.value_coe (radial t))

/-- The class of the radial diagram gives the identity of the cell module. -/
theorem cellModuleMap_radial (n : ℕ) :
    cellModuleMap (cellRep δ t z) (x := t) z (CellModule.classOf z (radial t)) rotation_radial n =
      LinearMap.id := by
  refine CellModule.hom_ext fun D => ?_
  rw [cellModuleMap_classOf (cellRep δ t z) (x := t) _ rotation_radial (y := n) D]
  exact act_radial D

section Hom

variable (V : AnnularRep (fun n : ℕ => n) δ)

/-- A vector that the concentric curve multiplies by `c` is multiplied by `c ^ e` by `e` of them. -/
theorem map_of_loops {c : ℂ} (v : V.space 0) (hv : V.map (Diagram.concentric 1) v = c • v) {n : ℕ}
    (D : Diagram 0 n) : V.map D v = c ^ D.loops • V.map D.deleteLoops v := by
  have h1 (e : ℕ) : V.map (Diagram.concentric e) v = c ^ e • v := by
    induction e with
    | zero =>
      have h : Diagram.concentric 0 = Diagram.id 0 :=
        Diagram.ext (funext fun x => x.elim (fun y => y.2.elim0) fun y => y.2.elim0) rfl
      rw [h, pow_zero, one_smul]
      exact LinearMap.congr_fun (V.map_id 0) v
    | succ e ih =>
      have h := LinearMap.congr_fun (V.map_comp (x := 0) (y := 0) (z := 0) (Diagram.concentric e)
        (Diagram.concentric 1)) v
      rw [LinearMap.comp_apply, hv, map_smul, ih, (Diagram.concentric_comp_concentric 1 e).2,
        (Diagram.concentric_comp_concentric 1 e).1, pow_zero, one_smul, smul_smul, add_comm] at h
      rw [← h, pow_succ']
  have h := LinearMap.congr_fun (V.map_comp (x := 0) (y := 0) (z := n) D.deleteLoops
    (Diagram.concentric D.loops)) v
  rw [LinearMap.comp_apply, h1, map_smul, (Diagram.comp_concentric D.deleteLoops D.loops).2.2,
    Diagram.comp_concentric_eq (D := D.deleteLoops) (D' := D) rfl rfl, pow_zero, one_smul] at h
  exact h.symm

/-- The homomorphisms from the cell module that take the class of the radial diagram to `v`. -/
def IsHomTo (v : V.space t) (f : ∀ n, CellModule t z n →ₗ[ℂ] V.space n) : Prop :=
  (∀ (n p : ℕ) (a : Diagram n p) (w : CellModule t z n),
    f p (CellModule.act δ z a w) = V.map a (f n w)) ∧ f t (CellModule.classOf z (radial t)) = v

/-- When the map is compatible with the values of all diagrams, it is the only homomorphism. -/
theorem isHomTo_iff_of_value (v : V.space t)
    (hv : 0 < t → V.map (Diagram.rotation t 1) v = (z : ℂ) • v)
    (h : ∀ (n : ℕ) (D : Diagram t n),
      cellModuleMap V (x := t) z v hv n (CellModule.value z D) = V.map D v)
    (f : ∀ n, CellModule t z n →ₗ[ℂ] V.space n) :
    IsHomTo V v f ↔ f = cellModuleMap V (x := t) z v hv := by
  have hc (n : ℕ) (D : CellDiagram t n) :
      cellModuleMap V (x := t) z v hv n (CellModule.classOf z D) = V.map D.diagram v :=
    cellModuleMap_classOf V (x := t) v hv (y := n) D
  constructor
  · rintro ⟨h1, h2⟩
    funext n
    refine CellModule.hom_ext fun D => ?_
    rw [hc, ← h2, ← h1, act_radial]
  · rintro rfl
    refine ⟨fun n p a w => ?_, ?_⟩
    · refine LinearMap.congr_fun (f := cellModuleMap V (x := t) z v hv p ∘ₗ CellModule.act δ z a)
        (g := V.map a ∘ₗ cellModuleMap V (x := t) z v hv n) (CellModule.hom_ext fun D => ?_) w
      rw [LinearMap.comp_apply, LinearMap.comp_apply, CellModule.act_classOf, map_smul, h, hc]
      exact (LinearMap.congr_fun (V.map_comp (x := t) (y := n) (z := p) a D.diagram) v).symm
    · rw [hc]
      exact LinearMap.congr_fun (V.map_id t) v

/-- The universal property for a positive weight: the map of a vector that all diagrams with fewer
than `t` curves joining the circles kill is the only homomorphism from the cell module that takes
the class of the radial diagram to the vector. -/
theorem isHomTo_iff (ht : 0 < t) (v : V.space t)
    (hv : V.map (Diagram.rotation t 1) v = (z : ℂ) • v)
    (hkill : ∀ (n : ℕ) (D : Diagram t n), D.throughCount < t → V.map D v = 0)
    (f : ∀ n, CellModule t z n →ₗ[ℂ] V.space n) :
    IsHomTo V v f ↔ f = cellModuleMap V (x := t) z v fun _ => hv := by
  refine isHomTo_iff_of_value V v _ (fun n D => ?_) f
  by_cases h : D.throughCount = t
  · have h0 : D.loops = 0 := by
      rw [Diagram.throughCount_eq_iff] at h
      exact D.loops_eq_zero (0, ⟨0, ht⟩) (h _)
    rw [show D = (⟨D, h, h0⟩ : CellDiagram t n).diagram from rfl, CellModule.value_coe]
    exact cellModuleMap_classOf V (x := t) v _ (y := n) ⟨D, h, h0⟩
  · rw [CellModule.value, dif_neg h, map_zero, hkill n D (lt_of_le_of_ne ?_ h)]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin t)

/-- The universal property for the weight `0`: the map of a vector that a curve around the hole
multiplies by `z + z⁻¹` is the only homomorphism from the cell module that takes the class of the
empty diagram to the vector. -/
theorem isHomTo_iff_zero (v : V.space 0)
    (hv : V.map (Diagram.concentric 1) v = ((z : ℂ) + (z⁻¹ : ℂˣ)) • v)
    (f : ∀ n, CellModule 0 z n →ₗ[ℂ] V.space n) :
    IsHomTo V v f ↔ f = cellModuleMap V (x := 0) z v nofun := by
  refine isHomTo_iff_of_value V v _ (fun n D => ?_) f
  have h : D.throughCount = 0 := (Diagram.throughCount_eq_iff D).2 fun x => x.2.elim0
  rw [CellModule.value, dif_pos h, map_smul, map_of_loops V v hv D]
  exact congrArg (_ • ·) (cellModuleMap_classOf V (x := 0) v _ (y := n) ⟨D.deleteLoops, h, rfl⟩)

end Hom

/-- The free representation on one generator of weight `t`: the combinations of diagrams. -/
noncomputable def free (δ : ℂ) (t : ℕ) : AnnularRep (fun n : ℕ => n) δ where
  space n := Diagram t n →₀ ℂ
  map a := Finsupp.linearCombination ℂ fun D => δ ^ a.circles D • Finsupp.single (a.comp D) 1
  map_id n := Finsupp.lhom_ext' fun D => LinearMap.ext_ring <| by
    simp [Diagram.circles_id_left, Diagram.id_comp]
  map_comp b a := Finsupp.lhom_ext' fun D => LinearMap.ext_ring <| by
    have h := Diagram.circles_assoc b a D
    simp [← pow_add, Diagram.comp_assoc, h]

/-- A diagram as an element of the free representation. -/
noncomputable def basis (δ : ℂ) {t n : ℕ} (D : Diagram t n) : (free δ t).space n :=
  (Finsupp.single D 1 : Diagram t n →₀ ℂ)

/-- A diagram is its value at the radial diagram. -/
theorem map_basis_id {n : ℕ} (D : Diagram t n) :
    (free δ t).map (x := t) (y := n) D (basis δ (Diagram.id t)) = basis δ D := by
  have h : Finsupp.linearCombination ℂ
      (fun D' : Diagram t t => δ ^ D.circles D' • Finsupp.single (D.comp D') (1 : ℂ))
      (Finsupp.single (Diagram.id t) 1) = Finsupp.single D 1 := by
    rw [Finsupp.linearCombination_single, Diagram.circles_id_right, Diagram.comp_id, pow_zero,
      one_smul, one_smul]
  exact h

/-- A diagram is no multiple of another one. -/
theorem smul_basis_ne (c : ℂ) {D D' : Diagram t t} (h : D ≠ D') : c • basis δ D ≠ basis δ D' := by
  have h' : c • (Finsupp.single D 1 : Diagram t t →₀ ℂ) ≠ Finsupp.single D' 1 := fun h1 => by
    simpa [h] using DFunLike.congr_fun h1 D'
  exact h'

/-- In the free representation on one generator of weight `0` a curve around the hole does not
multiply the generator by a number, and its map is not a homomorphism. -/
theorem not_isHomTo_free :
    ¬ IsHomTo (free δ 0) (basis δ (Diagram.id 0))
      (cellModuleMap (free δ 0) (x := 0) z (basis δ (Diagram.id 0)) nofun) := by
  rintro ⟨h, h0⟩
  have hD : (Diagram.concentric 1).throughCount = 0 := by decide
  have h1 := (h 0 0 (Diagram.concentric 1) (CellModule.classOf z (radial 0))).trans
    ((congrArg _ h0).trans (map_basis_id _))
  rw [CellModule.act_classOf, show (radial 0).diagram = Diagram.id 0 from rfl,
    Diagram.circles_id_right, Diagram.comp_id, pow_zero, one_smul, CellModule.value, dif_pos hD,
    map_smul, cellModuleMap_classOf (free δ 0) (x := 0) _ _ (y := 0), map_basis_id] at h1
  exact smul_basis_ne _ (fun h => zero_ne_one (congrArg Diagram.loops h)) h1

end Published.PlanarAlgebra.CellModuleMapSanity
