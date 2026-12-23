import Canon.Other.Proofs.Lemmas.Algebra.StandardFaces.SignGrading
import Canon.Other.Proofs.Lemmas.Skein.BandModel.DiagramGrading

/-!
# Leading-term data of skein algebras are graded by winding classes

When the basis of leading-term data consists of multiples of chord diagrams of a band graph, with
the band counts as the first coordinates of the exponents, the data are graded by the winding
classes of these counts modulo two, and every element fixed by all winding automorphisms has class
zero.
-/

noncomputable section

open Canon.ChordCalculus
open scoped Manifold ContDiff

namespace Canon.Skein.BandModel

open BandData StandardFaces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {o : ManifoldOrientation I F} {G : BandData F} {κ : Type*}

/-- The parities of the band coordinates of an exponent. -/
def bandParity (G : BandData F) (κ : Type*) :
    (Fin G.numEdges ⊕ κ → ℕ) →+ (Fin G.numEdges → ZMod 2) where
  toFun c e := (c (.inl e) : ZMod 2)
  map_zero' := funext fun _ => Nat.cast_zero
  map_add' _ _ := funext fun _ => Nat.cast_add _ _

/-- The winding class of an exponent. -/
def windingClass {M : Type*} [AddCommGroup M] (W : (Fin G.numEdges → ZMod 2) →+ M) (κ : Type*) :
    (Fin G.numEdges ⊕ κ → ℕ) →+ W.range :=
  W.rangeRestrict.comp (bandParity G κ)

/-- There are finitely many winding classes. -/
instance finite_range_windingClass {M : Type*} [AddCommGroup M]
    (W : (Fin G.numEdges → ZMod 2) →+ M) : Finite W.range :=
  (Set.finite_range W).to_subtype

/-- Each basis member is a multiple of a chord diagram with the band counts of its exponent. -/
def IsDiagramBasis (G : BandData F) {k : Type*} [Field k] {A : kˣ}
    {S : Shape (Fin G.numEdges ⊕ κ)} (D : Data S k (SkeinAlgebra o k A)) : Prop :=
  ∀ s : S.L, ∃ l, IsState G.sideDisc l ∧
    (∀ e, (ends l).countP (fun u => side u = (e, false)) = (s : Fin G.numEdges ⊕ κ → ℕ) (.inl e)) ∧
    ∃ u : k, D.basis s = u • diagramSkein o k A G l

variable (hG : IsBandGraph o G) {k : Type*} [Field k] {A : kˣ}
  {W : (Fin G.numEdges → ZMod 2) →+
    (CompactCircleMap I F → ZMod 2)}
  (hW : ∀ p l, IsState G.sideDisc l → ∀ Λ, G.IsAdmissible Λ l →
    ∀ L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval), L.support = G.supportSet I Λ l →
      L.windingSign (fun x => p.1 x.1) = (-1) ^
        (W (fun e => (((ends l).countP fun u => side u = (e, false) : ℕ) : ZMod 2)) p).val)
  {S : Shape (Fin G.numEdges ⊕ κ)} {D : Data S k (SkeinAlgebra o k A)}
  (hD : IsDiagramBasis G D)
include hG hW hD

/-- The winding automorphisms multiply the basis by the signs of its classes. -/
lemma windingEquiv_basis (p : CompactCircleMap I F)
    (s : S.L) :
    SkeinAlgebra.windingEquiv p.2.1 o k A (D.basis s) =
      (-1 : k) ^ (((windingClass W κ s : W.range) :
        CompactCircleMap I F → ZMod 2) p).val •
          D.basis s := by
  obtain ⟨l, hl, hcount, u, hu⟩ := hD s
  rw [hu, map_smul, hG.windingEquiv_diagramSkein k A hW p hl, smul_comm]
  simp only [windingClass, bandParity, AddMonoidHom.comp_apply, AddMonoidHom.coe_rangeRestrict,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk, hcount]

/-- Data with a basis of chord diagrams are graded by the winding classes. -/
theorem isGraded_windingClass (h2 : (-1 : k) ≠ 1) : D.IsGraded (windingClass W κ) :=
  Data.isGraded_of_signs h2 W.range.subtype Subtype.val_injective
    (fun p => (SkeinAlgebra.windingEquiv p.2.1 o k A).toAlgHom)
    (windingEquiv_basis hG hW hD)

/-- An element fixed by all winding automorphisms has winding class zero. -/
theorem mem_degreeZero_of_windingEquiv (h2 : (-1 : k) ≠ 1) {x : SkeinAlgebra o k A}
    (hx : ∀ p : CompactCircleMap I F,
      SkeinAlgebra.windingEquiv p.2.1 o k A x = x) :
    x ∈ Data.degreeZero (isGraded_windingClass hG hW hD h2) :=
  Data.mem_degreeZero_of_signs (cls := windingClass W κ) (D := D) h2 W.range.subtype
    Subtype.val_injective (fun p => (SkeinAlgebra.windingEquiv p.2.1 o k A).toAlgHom)
    (fun p s => windingEquiv_basis hG hW hD p s) (isGraded_windingClass hG hW hD h2) fun p => hx p

end Canon.Skein.BandModel

end
