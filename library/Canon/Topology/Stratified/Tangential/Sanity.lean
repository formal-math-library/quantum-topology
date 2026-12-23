import Canon.Topology.Stratified.Tangential
import Canon.Lemmas.CobordismProgram.Realization.UnitEquivalence
import Canon.Lemmas.SSet.UliftWeakEquivalence
import Canon.Lemmas.Topology.TangentialLift
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

section

open CategoryTheory MonoidalCategory SimplicialCategory Opposite Simplicial

/-- The point of `X` given by a map from the unit simplicial set to `Sing X`. -/
noncomputable def pointOfUnitHom {X : TopCat.{0}} (g : 𝟙_ SSet.{0} ⟶ TopCat.toSSet.obj X) : X :=
  TopCat.toSSetObj₀Equiv (SSet.yonedaEquiv (CartesianMonoidalCategory.toUnit Δ[0] ≫ g))

/-- The empty simplicially enriched category. -/
abbrev emptyEnriched : EnrichedCategory SSet.{0} Empty where
  Hom a := a.elim
  id a := a.elim
  comp a := a.elim
  id_comp a := a.elim
  comp_id a := a.elim
  assoc a := a.elim

/-- The empty simplicial set. -/
def emptySSet : SSet.{0} := (Functor.const _).obj PEmpty

/-- The map from the empty simplicial set. -/
def fromEmptySSet (X : SSet.{0}) : emptySSet ⟶ X where
  app _ := TypeCat.ofHom fun x => x.elim
  naturality _ _ _ := by ext x; exact x.elim

/-- Composing with an identity on the left of an enriched composite. -/
theorem eId_tensorHom_eComp {D : Type} [EnrichedCategory SSet.{0} D] {U : SSet.{0}} {P Q : D}
    (m : U ⟶ (P ⟶[SSet.{0}] Q)) :
    (eId SSet.{0} P ⊗ₘ m) ≫ eComp SSet.{0} P P Q = (λ_ U).hom ≫ m := by
  rw [tensorHom_def', Category.assoc,
    ((Iso.inv_comp_eq _).1 (e_id_comp (V := SSet.{0}) P Q)).trans (Category.comp_id _)]
  exact leftUnitor_naturality m

/-- Composing with an identity on the right of an enriched composite. -/
theorem tensorHom_eId_eComp {D : Type} [EnrichedCategory SSet.{0} D] {U : SSet.{0}} {P Q : D}
    (m : U ⟶ (P ⟶[SSet.{0}] Q)) :
    (m ⊗ₘ eId SSet.{0} Q) ≫ eComp SSet.{0} P Q Q = (ρ_ U).hom ≫ m := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc,
    ((Iso.inv_comp_eq _).1 (e_comp_id (V := SSet.{0}) P Q)).trans (Category.comp_id _)]
  exact rightUnitor_naturality m

/-- The left side of the naturality square of an identity graded transformation. -/
theorem unitBraiding_tensorHom_eId_eComp {D : Type} [EnrichedCategory SSet.{0} D]
    {U : SSet.{0}} {P Q : D} (m : U ⟶ (P ⟶[SSet.{0}] Q)) :
    ((𝟙_ (Center SSet.{0})).2.β U).hom ≫ (m ⊗ₘ eId SSet.{0} Q) ≫ eComp SSet.{0} P Q Q =
      (λ_ U).hom ≫ m := by
  change ((λ_ U).hom ≫ (ρ_ U).inv) ≫ (m ⊗ₘ eId SSet.{0} Q) ≫ eComp SSet.{0} P Q Q = _
  rw [Category.assoc, tensorHom_eId_eComp, Iso.inv_hom_id_assoc]

/-- The identity composed with itself is the identity. -/
theorem leftUnitor_inv_eId_tensorHom_eId_eComp {D : Type} [EnrichedCategory SSet.{0} D] (P : D) :
    (λ_ _).inv ≫ (eId SSet.{0} P ⊗ₘ eId SSet.{0} P) ≫ eComp SSet.{0} P P P = eId SSet.{0} P := by
  rw [eId_tensorHom_eComp, Iso.inv_hom_id_assoc]

/-- Simplices of `Sing X × Sing Y` are pairs of simplices. -/
theorem toSSetObjEquiv_μ {X Y : TopCat.{0}} (n : SimplexCategoryᵒᵖ)
    (a : (TopCat.toSSet.obj X).obj n) (b : (TopCat.toSSet.obj Y).obj n) (z) :
    TopCat.toSSetObjEquiv _ n ((Functor.LaxMonoidal.μ TopCat.toSSet X Y).app n (a, b)) z =
      (TopCat.toSSetObjEquiv _ n a z, TopCat.toSSetObjEquiv _ n b z) := by
  have h1 := congrArg (fun f => TopCat.toSSetObjEquiv _ n (f.app n (a, b)) z)
    (Functor.Monoidal.μ_fst TopCat.toSSet X Y)
  have h2 := congrArg (fun f => TopCat.toSSetObjEquiv _ n (f.app n (a, b)) z)
    (Functor.Monoidal.μ_snd TopCat.toSSet X Y)
  exact Prod.ext h1 h2

/-- Enriched composition in `VectInj.Simplicial` is pointwise composition of maps. -/
theorem toSSetObjEquiv_tensorHom_eComp {U U' : SSet.{0}} {P Q R : VectInj.Simplicial}
    (f : U ⟶ (P ⟶[SSet.{0}] Q)) (g : U' ⟶ (Q ⟶[SSet.{0}] R)) (n : SimplexCategoryᵒᵖ)
    (x : (U ⊗ U').obj n) (z) :
    (TopCat.toSSetObjEquiv ((show VectInj from P) ⟶[TopCat.{0}] (show VectInj from R)) n
      (((f ⊗ₘ g) ≫ eComp SSet.{0} P Q R).app n x) z).1 =
      (TopCat.toSSetObjEquiv ((show VectInj from Q) ⟶[TopCat.{0}] (show VectInj from R)) n
        (g.app n x.2) z).1.comp
      (TopCat.toSSetObjEquiv ((show VectInj from P) ⟶[TopCat.{0}] (show VectInj from Q)) n
        (f.app n x.1) z).1 :=
  congrArg (fun p => p.2.1.comp p.1.1) (toSSetObjEquiv_μ n (f.app n x.1) (g.app n x.2) z)

/-- A map from the point to `Sing X` has constant `1`-simplices. -/
theorem toSSetObjEquiv_app_unitHom {X : TopCat.{0}} (φ : 𝟙_ SSet.{0} ⟶ TopCat.toSSet.obj X)
    (u : (𝟙_ SSet.{0}).obj (op ⦋1⦌)) (z : stdSimplex ℝ (Fin 2)) :
    TopCat.toSSetObjEquiv X (op ⦋1⦌) (φ.app _ u) z = pointOfUnitHom φ :=
  (congrArg (fun s => TopCat.toSSetObjEquiv X (op ⦋1⦌) s z) (NatTrans.naturality_apply φ
    (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
    (SSet.yonedaEquiv (CartesianMonoidalCategory.toUnit Δ[0])))).trans
    (congrArg (TopCat.toSSetObjEquiv X (op ⦋0⦌) _) (Subsingleton.elim _ _))

namespace VectInj

/-- There is no linear injection `ℝᵐ → ℝⁿ` when `n < m`. -/
theorem isEmpty_hom_of_lt {m n : ℕ} (h : n < m) :
    IsEmpty ((⟨m⟩ : VectInj) ⟶[TopCat.{0}] ⟨n⟩) :=
  ⟨fun (f : {f : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) //
      Function.Injective f}) =>
    absurd (LinearMap.finrank_le_finrank_of_injective (f := f.1.toLinearMap) f.2)
      (by simp only [finrank_euclideanSpace_fin]; exact Nat.not_le.mpr h)⟩

/-- `ℝ⁰` is initial: the space of linear injections `ℝ⁰ → ℝⁿ` has exactly one point. -/
theorem hom_zero_unique (n : ℕ) :
    Nonempty ((⟨0⟩ : VectInj) ⟶[TopCat.{0}] ⟨n⟩) ∧
      Subsingleton ((⟨0⟩ : VectInj) ⟶[TopCat.{0}] ⟨n⟩) := by
  have hx : ∀ x : EuclideanSpace ℝ (Fin 0), x = 0 := fun x => PiLp.ext fun i => i.elim0
  refine ⟨⟨(⟨0, fun x y _ => (hx x).trans (hx y).symm⟩ : {f : EuclideanSpace ℝ (Fin 0) →L[ℝ]
    EuclideanSpace ℝ (Fin n) // Function.Injective f})⟩, ⟨fun f g => ?_⟩⟩
  exact Subtype.ext (ContinuousLinearMap.ext fun x => by rw [hx x, map_zero, map_zero])

/-- The hom-space `ℝ¹ ↪ ℝ¹` is a genuine space: `t ↦ (1 + t) • id` is a path from `id` to
`2 • id` (so it is not the discrete set of injections). -/
theorem joined_id_two_smul :
    Joined (X := ((⟨1⟩ : VectInj) ⟶[TopCat.{0}] ⟨1⟩))
      (⟨(1 : ℝ) • ContinuousLinearMap.id ℝ _, fun _ _ h =>
          smul_right_injective (EuclideanSpace ℝ (Fin 1)) (one_ne_zero : (1 : ℝ) ≠ 0) h⟩ :
        {f : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) // Function.Injective f})
      (⟨(2 : ℝ) • ContinuousLinearMap.id ℝ _, fun _ _ h =>
          smul_right_injective (EuclideanSpace ℝ (Fin 1)) (two_ne_zero : (2 : ℝ) ≠ 0) h⟩ :
        {f : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) // Function.Injective f}) :=
  ⟨{ toFun t := (⟨(1 + (t : ℝ)) • ContinuousLinearMap.id ℝ _, fun _ _ h =>
        smul_right_injective (EuclideanSpace ℝ (Fin 1))
          (by linarith [t.2.1] : (0 : ℝ) < 1 + t).ne' h⟩ :
        {f : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) // Function.Injective f})
     continuous_toFun := Continuous.subtype_mk (by fun_prop) _
     source' := Subtype.ext (congrArg (· • ContinuousLinearMap.id ℝ _) (add_zero (1 : ℝ)))
     target' := Subtype.ext (congrArg (· • ContinuousLinearMap.id ℝ _) one_add_one_eq_two) }⟩

/-- The hom-space `ℝ¹ ↪ ℝ¹` is unbounded, so not compact: it holds every non-zero scaling. -/
theorem not_compactSpace_hom_one_one :
    ¬ CompactSpace ((⟨1⟩ : VectInj) ⟶[TopCat.{0}] ⟨1⟩) := by
  intro h
  let X := {f : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) // Function.Injective f}
  have : CompactSpace X := h
  obtain ⟨C, hC⟩ := (isCompact_range
    (continuous_norm.comp continuous_subtype_val : Continuous fun f : X => ‖f.1‖)).bddAbove
  obtain ⟨a, ha⟩ := exists_nat_gt C
  have ha' : ((a : ℝ) + 1) ≠ 0 := by positivity
  have hle : ‖((a : ℝ) + 1) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))‖ ≤ C :=
    hC ⟨⟨_, fun _ _ e => smul_right_injective (EuclideanSpace ℝ (Fin 1)) ha' e⟩, rfl⟩
  rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_of_nonneg (by positivity)] at hle
  linarith

end VectInj

namespace TangentialStructure

/-- The empty ∞-category over `Vectinj` is a tangential structure. -/
theorem exists_isEmpty_carrier : ∃ τ : TangentialStructure, IsEmpty τ.carrier :=
  ⟨{ carrier := Empty
     enriched := emptyEnriched
     toVectInj := letI := emptyEnriched
       { obj a := a.elim
         map a := a.elim
         map_id a := a.elim
         map_comp a := a.elim } }, inferInstanceAs (IsEmpty Empty)⟩

/-- Every functor to `Vectinj` lifts along the unstructured tangential structure `id`. -/
theorem nonempty_lift_unstructured {E : Type} [EnrichedCategory SSet.{0} E]
    (T : EnrichedFunctor SSet.{0} E VectInj.Simplicial) :
    Nonempty (Lift ⟨VectInj.Simplicial, EnrichedFunctor.id SSet.{0} _⟩ T) :=
  ⟨Lift.ofStrict (τ := ⟨VectInj.Simplicial, EnrichedFunctor.id SSet.{0} _⟩) T
    { app X := eId SSet.{0} (T.obj X)
      naturality X Y := (unitBraiding_tensorHom_eId_eComp _).trans
        ((congrArg ((λ_ _).hom ≫ ·) (Category.comp_id (T.map X Y))).trans
          (eId_tensorHom_eComp (T.map X Y)).symm) }
    { app X := eId SSet.{0} (T.obj X)
      naturality X Y := (unitBraiding_tensorHom_eId_eComp (T.map X Y)).trans
        ((congrArg ((λ_ _).hom ≫ ·) (Category.comp_id (T.map X Y)).symm).trans
          (eId_tensorHom_eComp _).symm) }
    (fun X => leftUnitor_inv_eId_tensorHom_eId_eComp (T.obj X))
    (fun X => leftUnitor_inv_eId_tensorHom_eId_eComp (T.obj X))⟩

/-- The `n`-framing tangential structure selects `ℝⁿ`. -/
theorem framed_obj (n : ℕ) : (framed n).toVectInj.obj () = VectInj.mk n := rfl

/-- The constant functor at `ℝⁿ` on the point has an `n`-framing. -/
theorem nonempty_lift_framed_self (n : ℕ) : Nonempty ((framed n).Lift (framed n).toVectInj) :=
  ⟨Lift.ofStrict (EnrichedFunctor.id SSet.{0} _)
    { app X := eId SSet.{0} ((framed n).toVectInj.obj X)
      naturality X Y := (unitBraiding_tensorHom_eId_eComp _).trans
        ((congrArg ((λ_ _).hom ≫ ·) (Category.id_comp ((framed n).toVectInj.map X Y))).trans
          (eId_tensorHom_eComp ((framed n).toVectInj.map X Y)).symm) }
    { app X := eId SSet.{0} ((framed n).toVectInj.obj X)
      naturality X Y := (unitBraiding_tensorHom_eId_eComp ((framed n).toVectInj.map X Y)).trans
        ((congrArg ((λ_ _).hom ≫ ·) (Category.id_comp ((framed n).toVectInj.map X Y)).symm).trans
          (eId_tensorHom_eComp _).symm) }
    (fun _ => leftUnitor_inv_eId_tensorHom_eId_eComp _)
    (fun _ => leftUnitor_inv_eId_tensorHom_eId_eComp _)⟩

/-- A lift of a functor on the point has an object, for every model of the point. -/
theorem nonempty_source {τ : TangentialStructure} {n : ℕ}
    (L : τ.Lift (framed n).toVectInj) : Nonempty L.source := by
  obtain ⟨x, -⟩ := L.isDwyerKanEquivalence_proj.essSurj.mem_essImage
    (show HomotopyCategory (framed n).carrier from ())
  exact ⟨x⟩

/-- A point with tangent space `ℝ¹` has no `0`-framing (no map `T ⟶ ℝ⁰` in the triangle). -/
theorem isEmpty_lift_framed_zero_one : IsEmpty ((framed 0).Lift (framed 1).toVectInj) :=
  ⟨fun L => (nonempty_source L).elim fun x => absurd (show 0 = 1 from L.dim_eq x) zero_ne_one⟩

/-- A point with tangent space `ℝ⁰` has no `1`-framing (no map `ℝ¹ ⟶ T` in the triangle). -/
theorem isEmpty_lift_framed_one_zero : IsEmpty ((framed 1).Lift (framed 0).toVectInj) :=
  ⟨fun L => (nonempty_source L).elim fun x => absurd (show 1 = 0 from L.dim_eq x) one_ne_zero⟩

open CategoryTheory MonoidalCategory in
/-- Every `1`-framing of the point with tangent space `ℝ¹` has `inv` followed by `hom` equal to
the identity at the point (the inverse law of the triangle, false once the laws are dropped).
Catalogue: qt-def-tangential-structure-framing. -/
theorem framed_one_lift_inv_hom_id
    (L : (TangentialStructure.framed 1).Lift (TangentialStructure.framed 1).toVectInj)
    (X : L.source) :
    (λ_ _).inv ≫ (L.inv.app X ⊗ₘ L.hom.app X) ≫ eComp SSet.{0} _ _ _ = eId SSet.{0} _ :=
  L.inv_hom_id X

/-- The hom-objects of the walking edge `0 → 1` (`false → true`): `Δ[1]` from `0` to `1`,
the point on each object, empty from `1` to `0`. -/
def edgeHom (a b : Bool) : SSet.{0} := match a, b with
  | false, false => 𝟙_ SSet.{0}
  | false, true => Δ[1]
  | true, false => emptySSet
  | true, true => 𝟙_ SSet.{0}

/-- Composition in the walking edge. -/
def edgeComp (a b c : Bool) : edgeHom a b ⊗ edgeHom b c ⟶ edgeHom a c := match a, b, c with
  | false, false, false => (λ_ _).hom
  | false, false, true => (λ_ _).hom
  | false, true, false => CartesianMonoidalCategory.toUnit _
  | false, true, true => (ρ_ _).hom
  | true, false, false => CartesianMonoidalCategory.fst _ _
  | true, false, true => CartesianMonoidalCategory.toUnit _
  | true, true, false => CartesianMonoidalCategory.snd _ _
  | true, true, true => (λ_ _).hom

/-- Identities in the walking edge. -/
def edgeId (a : Bool) : 𝟙_ SSet.{0} ⟶ edgeHom a a := match a with
  | false => 𝟙 (𝟙_ SSet.{0})
  | true => 𝟙 (𝟙_ SSet.{0})

/-- Left unit law of the walking edge. -/
theorem edge_id_comp (a b : Bool) :
    (λ_ _).inv ≫ edgeId a ▷ _ ≫ edgeComp a a b = 𝟙 (edgeHom a b) := by
  cases a <;> cases b <;> ext n x <;> rfl

/-- Right unit law of the walking edge. -/
theorem edge_comp_id (a b : Bool) :
    (ρ_ _).inv ≫ _ ◁ edgeId b ≫ edgeComp a b b = 𝟙 (edgeHom a b) := by
  cases a <;> cases b <;> ext n x <;> rfl

/-- Associativity in the walking edge. -/
theorem edge_assoc (a b c d : Bool) :
    (α_ _ _ _).inv ≫ edgeComp a b c ▷ _ ≫ edgeComp a c d =
      _ ◁ edgeComp b c d ≫ edgeComp a b d := by
  cases a <;> cases b <;> cases c <;> cases d <;> ext n ⟨x, y, z⟩ <;>
    first | rfl | (exact PEmpty.elim x) | (exact PEmpty.elim y)

/-- The walking edge `0 → 1` as a simplicially enriched category, `Hom(0, 1) = Δ[1]`. -/
abbrev edgeEnriched : EnrichedCategory SSet.{0} Bool where
  Hom := edgeHom
  id := edgeId
  comp := edgeComp
  id_comp := edge_id_comp
  comp_id := edge_comp_id
  assoc := edge_assoc

/-- `ℝ¹` as an object of `VectInj.Simplicial`. -/
abbrev edgeObj : VectInj.Simplicial := VectInj.mk 1

end TangentialStructure

/-- A `V`-enriched functor `G : C → D` gives a `W`-enriched functor between the
categories with hom-objects transported along a lax monoidal functor `F : V → W`, acting by `F`
on hom-objects. -/
noncomputable def transportFunctor {V W : Type*} [Category V] [MonoidalCategory V] [Category W]
    [MonoidalCategory W] (F : V ⥤ W) [F.LaxMonoidal] {C D : Type*} [EnrichedCategory V C]
    [EnrichedCategory V D] (G : EnrichedFunctor V C D) :
    EnrichedFunctor W (TransportEnrichment F C) (TransportEnrichment F D) where
  obj := G.obj
  map X Y := F.map (G.map X Y)
  map_id X := by
    rw [TransportEnrichment.eId_eq, TransportEnrichment.eId_eq F (C := D) (G.obj X),
      Category.assoc, ← F.map_comp]
    exact congrArg (fun f => Functor.LaxMonoidal.ε F ≫ F.map f) (G.map_id (X : C))
  map_comp X Y Z := by
    rw [TransportEnrichment.eComp_eq,
      TransportEnrichment.eComp_eq F (C := D) (G.obj X) (G.obj Y) (G.obj Z), Category.assoc,
      ← F.map_comp, Functor.LaxMonoidal.μ_natural_assoc, ← F.map_comp]
    exact congrArg (fun f => Functor.LaxMonoidal.μ F _ _ ≫ F.map f) (G.map_comp (X : C) Y Z)

/-- An object of a preorder `P` regarded as a category (one morphism `a → b` iff
`a ≤ b`); `P = ℕ` is the source's poset `ℤ≥0`, `P = Fin (n + 1)` its truncation `[n]`. -/
structure PosetObj (P : Type) : Type where
  /-- The element of `P`. -/
  val : P

namespace PosetObj

variable {P : Type} [Preorder P]

/-- A preorder as a topological category: the hom-space `a → b` is a point if `a ≤ b`,
else empty. -/
noncomputable instance : EnrichedCategory TopCat.{0} (PosetObj P) where
  Hom a b := TopCat.of {_u : Unit // a.val ≤ b.val}
  id _ := TopCat.ofHom ⟨fun _ => ⟨(), le_rfl⟩, continuous_const⟩
  comp _ _ _ := TopCat.ofHom ⟨fun p => ⟨(), p.1.2.trans p.2.2⟩, continuous_of_const fun _ _ => rfl⟩
  id_comp _ _ := by ext
  comp_id _ _ := by ext
  assoc _ _ _ _ := by ext

/-- A preorder as a simplicially enriched category (singular complexes of the hom-spaces,
all of them empty or a point). -/
abbrev Simplicial (P : Type) [Preorder P] : Type :=
  TransportEnrichment TopCat.toSSet.{0} (PosetObj P)

/-- A monotone map `f : P → Q` as a functor of topological poset categories. -/
noncomputable def mapTop {Q : Type} [Preorder Q] (f : P →o Q) :
    EnrichedFunctor TopCat.{0} (PosetObj P) (PosetObj Q) where
  obj a := ⟨f a.val⟩
  map _ _ := TopCat.ofHom ⟨fun h => ⟨(), f.monotone h.2⟩, continuous_of_const fun _ _ => rfl⟩
  map_id _ := by ext x; rfl
  map_comp _ _ _ := by ext x; rfl

/-- The poset category is not indiscrete: there is no morphism `2 → 1` in `ℤ≥0`. -/
theorem isEmpty_hom_two_one : IsEmpty ((⟨2⟩ : PosetObj ℕ) ⟶[TopCat.{0}] ⟨1⟩) :=
  ⟨fun h => absurd h.2 (by decide)⟩

/-- There is a morphism `1 → 2` in `ℤ≥0`. -/
theorem nonempty_hom_one_two : Nonempty ((⟨1⟩ : PosetObj ℕ) ⟶[TopCat.{0}] ⟨2⟩) :=
  ⟨(⟨(), by decide⟩ : {_u : Unit // 1 ≤ 2})⟩

/-- The top object `2` of the truncation `[2] = {0, 1, 2}`, the object that the structure
`[2] → Vectinj` sends to the plane `ℝ²` (a genuine object of the poset category, not its
bottom `0`).
Catalogue: qt-def-tangential-structure. -/
def truncTop : PosetObj (Fin 3) := ⟨2⟩

end PosetObj

namespace VectInj

/-- The standard inclusion `ℝᵐ ↪ ℝⁿ` (`m ≤ n`) onto the first `m` coordinates, as a point
in the space of injective linear maps (see p. 14 of the source). -/
noncomputable def stdInclusion {m n : ℕ} (h : m ≤ n) :
    {f : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) // Function.Injective f} :=
  ⟨LinearMap.toContinuousLinearMap
    { toFun x := WithLp.toLp 2 fun j => if hj : (j : ℕ) < m then x ⟨j, hj⟩ else 0
      map_add' x y := by
        ext j; by_cases hj : (j : ℕ) < m <;> simp only [hj, ↓reduceDIte, PiLp.add_apply, add_zero]
      map_smul' c x := by
        ext j; by_cases hj : (j : ℕ) < m <;>
          simp only [hj, ↓reduceDIte, RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, mul_zero] },
    fun x y hxy => PiLp.ext fun i => by
      simpa only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        Fin.val_castLE, Fin.is_lt, ↓reduceDIte, Fin.eta] using
        congrArg (fun v : EuclideanSpace ℝ (Fin n) => v (Fin.castLE h i)) hxy⟩

/-- The inclusion keeps the first `m` coordinates and pads with zeros. -/
@[simp] theorem stdInclusion_apply {m n : ℕ} (h : m ≤ n) (x : EuclideanSpace ℝ (Fin m))
    (j : Fin n) : (stdInclusion h).1 x j = if hj : (j : ℕ) < m then x ⟨j, hj⟩ else 0 := rfl

/-- The plane `ℝ²` as an object of `Vectinj` (the rank-2 object). -/
def plane : VectInj := ⟨2⟩

/-- The underlying space of `plane` is two-dimensional. -/
theorem finrank_plane_space : Module.finrank ℝ plane.space = 2 := finrank_euclideanSpace_fin

/-- The standard injection `ℝ¹ ↪ ℝ²` (first coordinate) as a point of the hom-space
`ℝ¹ ↪ ℝ²` of `Vectinj`. -/
noncomputable def lineInPlane : ((⟨1⟩ : VectInj) ⟶[TopCat.{0}] plane) :=
  (stdInclusion (by decide : 1 ≤ 2) :
    {f : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) // Function.Injective f})

/-- `ℝ¹ ↪ ℝ²` sends `e₀` to `e₀`. -/
theorem lineInPlane_single :
    (show {f : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) // Function.Injective f}
      from lineInPlane).1 (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  ext j
  fin_cases j <;> rfl

/-- `ℝ¹ ↪ ℝ²` is not surjective: `e₁` is not in its range (so the hom-space `ℝ¹ ↪ ℝ²` is not the
space of isomorphisms). -/
theorem lineInPlane_not_surjective :
    ¬ Function.Surjective (show {f : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) //
      Function.Injective f} from lineInPlane).1 := fun hs => by
  obtain ⟨x, hx⟩ := hs (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hx
  change (if hj : ((1 : Fin 2) : ℕ) < 1 then x ⟨1, hj⟩ else 0) =
    EuclideanSpace.single (1 : Fin 2) (1 : ℝ) 1 at this
  rw [dif_neg (by decide)] at this
  exact zero_ne_one (this.trans rfl)

end VectInj

namespace PosetObj

/-- The Euclidean injections functor `ε : ℤ≥0 → Vectinj` (topological level): `n ↦ ℝⁿ`,
`m ≤ n ↦` the inclusion onto the first `m` coordinates (source p. 14). -/
noncomputable def euclideanTop : EnrichedFunctor TopCat.{0} (PosetObj ℕ) VectInj where
  obj n := ⟨n.val⟩
  map _ _ := TopCat.ofHom ⟨fun h => VectInj.stdInclusion h.2, continuous_of_const fun _ _ => rfl⟩
  map_id n := by
    ext x
    exact Subtype.ext (ContinuousLinearMap.ext fun v => PiLp.ext fun j => dif_pos j.2)
  map_comp l m n := by
    ext ⟨a, b⟩
    refine Subtype.ext (ContinuousLinearMap.ext fun v => PiLp.ext fun j => ?_)
    have := a.2
    have := b.2
    change (if hj : (j : ℕ) < l.val then v ⟨j, hj⟩ else 0) =
      if hj : (j : ℕ) < m.val then (if hj' : (j : ℕ) < l.val then v ⟨j, hj'⟩ else 0) else 0
    split_ifs <;> first | rfl | omega

/-- `ε(1 ≤ 2) : ℝ¹ ↪ ℝ²` is the standard injection `lineInPlane`. -/
theorem euclideanTop_map_one_two :
    euclideanTop.map ⟨1⟩ ⟨2⟩ (⟨(), by decide⟩ : {_u : Unit // 1 ≤ 2}) = VectInj.lineInPlane := rfl

end PosetObj

namespace TangentialStructure

/-- The source's `ε : ℤ≥0 → Vectinj`, `ℝ⁰ ↪ ℝ¹ ↪ ⋯` (p. 14), as a tangential structure: the
poset `ℤ≥0` over `Vectinj`, `n ↦ ℝⁿ`, `m ≤ n ↦` the inclusion onto the first `m` coordinates. -/
noncomputable def sequence : TangentialStructure where
  carrier := PosetObj.Simplicial ℕ
  toVectInj := transportFunctor TopCat.toSSet.{0} PosetObj.euclideanTop

/-- `Fin.val : [n] = {0, …, n} → ℤ≥0` as a monotone map. -/
def valHom (n : ℕ) : Fin (n + 1) →o ℕ := ⟨Fin.val, fun _ _ h => Fin.val_fin_le.mpr h⟩

/-- The inclusion `[n] = (ℤ≥0)_{/n} → ℤ≥0` as a functor of simplicially enriched
categories. -/
noncomputable def truncationFunctor (n : ℕ) :
    EnrichedFunctor SSet.{0} (PosetObj.Simplicial (Fin (n + 1))) (PosetObj.Simplicial ℕ) :=
  transportFunctor TopCat.toSSet.{0} (PosetObj.mapTop (valHom n))

/-- The source's display (2): `[n] = (ℤ≥0)_{/n} → ℤ≥0 → Vectinj`, `ℝ⁰ ↪ ℝ¹ ↪ ⋯ ↪ ℝⁿ` (p. 14),
as a tangential structure (the tangential structure of vari-framed `n`-manifolds,
Definition 2.24). -/
noncomputable def truncated (n : ℕ) : TangentialStructure where
  carrier := PosetObj.Simplicial (Fin (n + 1))
  toVectInj := EnrichedFunctor.comp SSet.{0} (truncationFunctor n) sequence.toVectInj

/-- `[2] → Vectinj`: `ℝ⁰ ↪ ℝ¹ ↪ ℝ²`, the truncation of `ε` containing the rank-2 object. -/
noncomputable def truncatedTwo : TangentialStructure := truncated 2

/-- The unstructured tangential structure `id : Vectinj → Vectinj` (every functor lifts along it,
`nonempty_lift_unstructured`). -/
noncomputable def unstructured : TangentialStructure :=
  ⟨VectInj.Simplicial, EnrichedFunctor.id SSet.{0} VectInj.Simplicial⟩

/-- `ε` sends `n` to `ℝⁿ`. -/
theorem sequence_obj (n : ℕ) : sequence.toVectInj.obj (⟨n⟩ : PosetObj ℕ) = VectInj.mk n := rfl

/-- `[2] → Vectinj` sends `2` to `ℝ²` (= `plane`). -/
theorem truncatedTwo_obj_two :
    truncatedTwo.toVectInj.obj (⟨2⟩ : PosetObj (Fin 3)) = VectInj.plane := rfl

/-- `[2] → Vectinj` sends `0` to `ℝ⁰`. -/
theorem truncatedTwo_obj_zero :
    truncatedTwo.toVectInj.obj (⟨0⟩ : PosetObj (Fin 3)) = VectInj.mk 0 := rfl

/-- The unstructured tangential structure is the identity on objects. -/
theorem unstructured_obj (V : VectInj.Simplicial) : unstructured.toVectInj.obj V = V := rfl

/-- The factorisation `[2] → ℤ≥0 → Vectinj` of display (2) (p. 14), read as a lift: the
`[2]`-structure `ℝ⁰ ↪ ℝ¹ ↪ ℝ²` lifts along `ε : ℤ≥0 → Vectinj` via the inclusion `[2] ⊂ ℤ≥0`,
the triangle commuting on the nose (identity components). -/
noncomputable def inclusionLift : Lift sequence truncatedTwo.toVectInj :=
  Lift.ofStrict (truncationFunctor 2)
    { app X := eId SSet.{0} (truncatedTwo.toVectInj.obj X)
      naturality X Y := (unitBraiding_tensorHom_eId_eComp _).trans
        (eId_tensorHom_eComp (truncatedTwo.toVectInj.map X Y)).symm }
    { app X := eId SSet.{0} (truncatedTwo.toVectInj.obj X)
      naturality X Y := (unitBraiding_tensorHom_eId_eComp (truncatedTwo.toVectInj.map X Y)).trans
        (eId_tensorHom_eComp _).symm }
    (fun _ => leftUnitor_inv_eId_tensorHom_eId_eComp _)
    (fun _ => leftUnitor_inv_eId_tensorHom_eId_eComp _)

/-- The lifted functor is the inclusion `[2] ⊂ ℤ≥0`: `1 ↦ 1`. -/
theorem inclusionLift_functor_obj_one :
    inclusionLift.functor.obj (⟨1⟩ : PosetObj (Fin 3)) = (⟨1⟩ : PosetObj ℕ) := rfl

/-- The lifted functor is not constant: `0` and `2` go to distinct objects of `ℤ≥0`. -/
theorem inclusionLift_functor_obj_ne :
    inclusionLift.functor.obj (⟨0⟩ : PosetObj (Fin 3)) ≠
      inclusionLift.functor.obj (⟨2⟩ : PosetObj (Fin 3)) :=
  fun h => absurd (congrArg PosetObj.val h) (by decide)

/-- The lift's components are identities, so its triangle commutes on the nose on objects. -/
theorem inclusionLift_comp_obj (X : PosetObj (Fin 3)) :
    (EnrichedFunctor.comp SSet.{0} inclusionLift.functor sequence.toVectInj).obj X =
      truncatedTwo.toVectInj.obj X := rfl

end TangentialStructure

namespace TangentialStructure

/-- The point `a • id` of the hom-simplicial set `ℝ¹ ↪ ℝ¹`, for `a ≠ 0`. -/
noncomputable def edgeScalarPoint (a : ℝ) (ha : a ≠ 0) :
    𝟙_ SSet.{0} ⟶ (edgeObj ⟶[SSet.{0}] edgeObj) :=
  Functor.LaxMonoidal.ε TopCat.toSSet.{0} ≫ TopCat.toSSet.map (TopCat.ofHom
    (ContinuousMap.const _ (⟨a • ContinuousLinearMap.id ℝ _, fun _ _ h =>
      smul_right_injective (EuclideanSpace ℝ (Fin 1)) ha h⟩ :
        {f : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) // Function.Injective f})))

/-- Composing the points `a • id` and then `b • id` gives the identity when `b * a = 1`. -/
theorem edgeScalarPoint_comp (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hab : b * a = 1) :
    (λ_ _).inv ≫ (edgeScalarPoint a ha ⊗ₘ edgeScalarPoint b hb) ≫
      eComp SSet.{0} edgeObj edgeObj edgeObj = eId SSet.{0} edgeObj := by
  ext n x
  apply (TopCat.toSSetObjEquiv _ n).injective
  ext z : 1
  apply Subtype.ext
  refine (toSSetObjEquiv_tensorHom_eComp (edgeScalarPoint a ha) (edgeScalarPoint b hb) n
    _ z).trans ?_
  change (b • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).comp
    (a • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) = ContinuousLinearMap.id ℝ _
  ext v : 1
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply, smul_smul, hab, one_smul]

/-- The maps of `edgeConstTwo`, sending the edge to the constant simplex at `2 • id`
(each map factors through the point `𝟙_`, except the one out of the empty hom-object). -/
noncomputable def edgeConstTwoMap (a b : Bool) :
    edgeHom a b ⟶ (edgeObj ⟶[SSet.{0}] edgeObj) :=
  match a, b with
  | false, false => CartesianMonoidalCategory.toUnit _ ≫ eId SSet.{0} edgeObj
  | false, true => CartesianMonoidalCategory.toUnit _ ≫ edgeScalarPoint 2 two_ne_zero
  | true, false => fromEmptySSet _
  | true, true => CartesianMonoidalCategory.toUnit _ ≫ eId SSet.{0} edgeObj

/-- The functor from the walking edge to `Vectinj` sending both objects to `ℝ¹` and the
edge `Δ[1]` to the constant simplex at `2 • id`. -/
noncomputable def edgeConstTwo :
    @EnrichedFunctor SSet.{0} _ _ Bool edgeEnriched VectInj.Simplicial _ :=
  letI := edgeEnriched
  { obj _ := edgeObj
    map := edgeConstTwoMap
    map_id a := by
      cases a <;>
      · change 𝟙 (𝟙_ SSet.{0}) ≫ CartesianMonoidalCategory.toUnit _ ≫ eId SSet.{0} edgeObj = _
        rw [← Category.assoc, CartesianMonoidalCategory.toUnit_unique (_ ≫ _) (𝟙 _),
          Category.id_comp]
    map_comp a b c := by
      have point_comp : ∀ {U₁ U₂ W : SSet.{0}} {A B C : VectInj.Simplicial}
          (w : U₁ ⊗ U₂ ⟶ W) (u : W ⟶ 𝟙_ SSet.{0}) (u₁ : U₁ ⟶ 𝟙_ SSet.{0})
          (u₂ : U₂ ⟶ 𝟙_ SSet.{0}) (x : 𝟙_ SSet.{0} ⟶ (A ⟶[SSet.{0}] B))
          (y : 𝟙_ SSet.{0} ⟶ (B ⟶[SSet.{0}] C)) (z : 𝟙_ SSet.{0} ⟶ (A ⟶[SSet.{0}] C))
          (_ : (λ_ _).inv ≫ (x ⊗ₘ y) ≫ eComp SSet.{0} A B C = z),
          w ≫ u ≫ z = ((u₁ ≫ x) ⊗ₘ (u₂ ≫ y)) ≫ eComp SSet.{0} A B C := by
        intro U₁ U₂ W A B C w u u₁ u₂ x y z h
        rw [← h, ← tensorHom_comp_tensorHom]
        calc _ = (w ≫ u) ≫ ((λ_ _).inv ≫ (x ⊗ₘ y) ≫ eComp SSet.{0} A B C) := by
                simp only [Category.assoc]
          _ = ((u₁ ⊗ₘ u₂) ≫ (λ_ _).hom) ≫ ((λ_ _).inv ≫ (x ⊗ₘ y) ≫ eComp SSet.{0} A B C) :=
                congrArg (· ≫ _) (CartesianMonoidalCategory.toUnit_unique _ _)
          _ = _ := by simp only [Category.assoc, Iso.hom_inv_id_assoc]
      have hl : ∀ m : 𝟙_ SSet.{0} ⟶ (edgeObj ⟶[SSet.{0}] edgeObj),
          (λ_ _).inv ≫ (eId SSet.{0} edgeObj ⊗ₘ m) ≫ eComp SSet.{0} edgeObj edgeObj edgeObj = m :=
        fun m => by rw [eId_tensorHom_eComp, Iso.inv_hom_id_assoc]
      have hr : ∀ m : 𝟙_ SSet.{0} ⟶ (edgeObj ⟶[SSet.{0}] edgeObj),
          (λ_ _).inv ≫ (m ⊗ₘ eId SSet.{0} edgeObj) ≫ eComp SSet.{0} edgeObj edgeObj edgeObj = m :=
        fun m => by rw [tensorHom_eId_eComp, ← unitors_equal, Iso.inv_hom_id_assoc]
      cases a <;> cases b <;> cases c
      · exact point_comp _ _ _ _ _ _ _ (leftUnitor_inv_eId_tensorHom_eId_eComp edgeObj)
      · exact point_comp _ _ _ _ _ _ _ (hl _)
      · ext n ⟨x, y⟩; exact PEmpty.elim y
      · exact point_comp _ _ _ _ _ _ _ (hr _)
      · ext n ⟨x, y⟩; exact PEmpty.elim x
      · ext n ⟨x, y⟩; exact PEmpty.elim x
      · ext n ⟨x, y⟩; exact PEmpty.elim y
      · exact point_comp _ _ _ _ _ _ _ (leftUnitor_inv_eId_tensorHom_eId_eComp edgeObj) }

/-- The functor from the walking edge to the point `∗` of `framed 1`. -/
noncomputable def edgeToPoint :
    @EnrichedFunctor SSet.{0} _ _ Bool edgeEnriched (framed 1).carrier _ :=
  letI := edgeEnriched
  { obj _ := ()
    map _ _ := CartesianMonoidalCategory.toUnit _
    map_id _ := CartesianMonoidalCategory.toUnit_unique _ _
    map_comp _ _ _ := CartesianMonoidalCategory.toUnit_unique _ _ }

/-- On the walking edge, the functor `edgeConstTwo` (both objects to `ℝ¹`, the edge to the constant
simplex at `2 • id`) has a lift along `framed 1`, with components `id` at `0` and `2 • id` at `1`;
and no functor to the point composes with `framed 1` to `edgeConstTwo`, so that lift's triangle
commutes only up to its non-identity component (false once a lift must make the triangle commute
on the nose).
Catalogue: qt-def-tangential-structure-framing. -/
theorem nonempty_lift_framed_edgeConstTwo :
    Nonempty (@Lift (framed 1) Bool edgeEnriched edgeConstTwo) ∧
      ∀ F : @EnrichedFunctor SSet.{0} _ _ Bool edgeEnriched (framed 1).carrier _,
        @EnrichedFunctor.comp SSet.{0} _ _ Bool _ _ edgeEnriched _ _ F (framed 1).toVectInj ≠
          edgeConstTwo := by
  let := edgeEnriched
  have point_naturality : ∀ {U : SSet.{0}} {A B B' C : VectInj.Simplicial}
      (u v : U ⟶ 𝟙_ SSet.{0}) (x : 𝟙_ SSet.{0} ⟶ (A ⟶[SSet.{0}] B))
      (y : 𝟙_ SSet.{0} ⟶ (B ⟶[SSet.{0}] C)) (x' : 𝟙_ SSet.{0} ⟶ (A ⟶[SSet.{0}] B'))
      (y' : 𝟙_ SSet.{0} ⟶ (B' ⟶[SSet.{0}] C))
      (_ : (λ_ _).inv ≫ (x ⊗ₘ y) ≫ eComp SSet.{0} A B C =
        (λ_ _).inv ≫ (x' ⊗ₘ y') ≫ eComp SSet.{0} A B' C),
      ((𝟙_ (Center SSet.{0})).2.β U).hom ≫ ((u ≫ x) ⊗ₘ y) ≫ eComp SSet.{0} A B C =
        (x' ⊗ₘ (v ≫ y')) ≫ eComp SSet.{0} A B' C := by
    intro U A B B' C u v x y x' y' h
    have e1 : (u ≫ x) ⊗ₘ y = (u ⊗ₘ 𝟙 (𝟙_ SSet.{0})) ≫ (x ⊗ₘ y) := by
      rw [tensorHom_comp_tensorHom, Category.id_comp]
    have e2 : x' ⊗ₘ (v ≫ y') = (𝟙 (𝟙_ SSet.{0}) ⊗ₘ v) ≫ (x' ⊗ₘ y') := by
      rw [tensorHom_comp_tensorHom, Category.id_comp]
    have k1 : ((λ_ U).hom ≫ (ρ_ U).inv) ≫ ((u ⊗ₘ 𝟙 (𝟙_ SSet.{0})) ≫ (x ⊗ₘ y)) ≫
        eComp SSet.{0} A B C = (((λ_ U).hom ≫ (ρ_ U).inv) ≫ (u ⊗ₘ 𝟙 (𝟙_ SSet.{0})) ≫
          (λ_ _).hom) ≫ ((λ_ _).inv ≫ (x ⊗ₘ y) ≫ eComp SSet.{0} A B C) := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    change ((λ_ U).hom ≫ (ρ_ U).inv) ≫ ((u ≫ x) ⊗ₘ y) ≫ eComp SSet.{0} A B C = _
    have k2 : ((𝟙 (𝟙_ SSet.{0}) ⊗ₘ v) ≫ (x' ⊗ₘ y')) ≫ eComp SSet.{0} A B' C =
        ((𝟙 (𝟙_ SSet.{0}) ⊗ₘ v) ≫ (λ_ _).hom) ≫
          ((λ_ _).inv ≫ (x' ⊗ₘ y') ≫ eComp SSet.{0} A B' C) := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [e1, e2, k1, k2, h]
    exact congrArg (· ≫ _) (CartesianMonoidalCategory.toUnit_unique _ _)
  have leftUnitor_inv_eId_tensorHom_eComp : ∀ m : 𝟙_ SSet.{0} ⟶ (edgeObj ⟶[SSet.{0}] edgeObj),
      (λ_ _).inv ≫ (eId SSet.{0} edgeObj ⊗ₘ m) ≫ eComp SSet.{0} edgeObj edgeObj edgeObj = m :=
    fun m => by rw [eId_tensorHom_eComp, Iso.inv_hom_id_assoc]
  have leftUnitor_inv_tensorHom_eId_eComp : ∀ m : 𝟙_ SSet.{0} ⟶ (edgeObj ⟶[SSet.{0}] edgeObj),
      (λ_ _).inv ≫ (m ⊗ₘ eId SSet.{0} edgeObj) ≫ eComp SSet.{0} edgeObj edgeObj edgeObj = m :=
    fun m => by rw [tensorHom_eId_eComp, ← unitors_equal, Iso.inv_hom_id_assoc]
  refine ⟨⟨Lift.ofStrict (τ := framed 1) (T := edgeConstTwo) edgeToPoint
      { app b := bif b then edgeScalarPoint 2 two_ne_zero else eId SSet.{0} edgeObj
        naturality a b := ?_ }
      { app b := bif b then edgeScalarPoint (1 / 2) (by norm_num) else eId SSet.{0} edgeObj
        naturality a b := ?_ }
      (fun b => ?_) (fun b => ?_)⟩, ?_⟩
  · cases a <;> cases b
    · exact point_naturality _ _ _ _ _ _ rfl
    · exact point_naturality _ _ _ _ _ _ rfl
    · ext n ⟨x, y⟩; exact PEmpty.elim y
    · exact point_naturality _ _ _ _ _ _ ((leftUnitor_inv_eId_tensorHom_eComp _).trans
        (leftUnitor_inv_tensorHom_eId_eComp _).symm)
  · cases a <;> cases b
    · exact point_naturality _ _ _ _ _ _ rfl
    · exact point_naturality _ _ _ _ _ _ ((edgeScalarPoint_comp 2 (1 / 2) two_ne_zero
        (by norm_num) (by norm_num)).trans (leftUnitor_inv_eId_tensorHom_eId_eComp _).symm)
    · ext n ⟨x, y⟩; exact PEmpty.elim y
    · exact point_naturality _ _ _ _ _ _ ((leftUnitor_inv_eId_tensorHom_eComp _).trans
        (leftUnitor_inv_tensorHom_eId_eComp _).symm)
  · cases b
    · exact leftUnitor_inv_eId_tensorHom_eId_eComp edgeObj
    · exact edgeScalarPoint_comp 2 (1 / 2) two_ne_zero (by norm_num) (by norm_num)
  · cases b
    · exact leftUnitor_inv_eId_tensorHom_eId_eComp edgeObj
    · exact edgeScalarPoint_comp (1 / 2) 2 (by norm_num) two_ne_zero (by norm_num)
  · intro F h
    let P : @EnrichedFunctor SSet.{0} _ _ Bool edgeEnriched VectInj.Simplicial _ → Prop :=
      fun G => ∀ (z : stdSimplex ℝ (Fin 2)) w, ‖(TopCat.toSSetObjEquiv _ (op ⦋1⦌)
        ((G.map false true).app _ (SSet.yonedaEquiv (𝟙 Δ[1]))) z).1 w‖ = ‖w‖
    have h1 : P (EnrichedFunctor.comp SSet.{0} F (framed 1).toVectInj) := fun _ _ => rfl
    have h2 : P edgeConstTwo := h ▸ h1
    let z0 : stdSimplex ℝ (Fin 2) := ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩
    have e := h2 z0 (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    change ‖(2 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ =
      ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ at e
    rw [norm_smul] at e
    norm_num at e

/-- Some functor to `Vectinj` has a lift along `framed 1` although no functor to the point
composes with `framed 1` to it: a lift along `framed 1` is a functor with a natural isomorphism
of the triangle, not a functor making the triangle commute on the nose.
Catalogue: qt-def-tangential-structure-framing. -/
theorem exists_lift_framed_one_comp_ne :
    ∃ (E : Type) (_ : EnrichedCategory SSet.{0} E)
      (T : EnrichedFunctor SSet.{0} E VectInj.Simplicial),
      Nonempty ((framed 1).Lift T) ∧
        ∀ F : EnrichedFunctor SSet.{0} E (framed 1).carrier,
          EnrichedFunctor.comp SSet.{0} F (framed 1).toVectInj ≠ T :=
  ⟨Bool, edgeEnriched, edgeConstTwo, nonempty_lift_framed_edgeConstTwo⟩

/-- In `Vectinj`, if the point `a : P ↪ Q` followed by the point `b : Q ↪ P` composes to
the identity of `P`, then `b` followed by `a` composes to the identity of `Q` (`b` is injective and
`b ∘ a = id` makes it surjective, so `a` is its inverse). -/
theorem point_comp_eq_eId_swap {P Q : VectInj.Simplicial}
    (a : 𝟙_ SSet.{0} ⟶ (P ⟶[SSet.{0}] Q)) (b : 𝟙_ SSet.{0} ⟶ (Q ⟶[SSet.{0}] P))
    (h : (λ_ _).inv ≫ (a ⊗ₘ b) ≫ eComp SSet.{0} P Q P = eId SSet.{0} P) :
    (λ_ _).inv ≫ (b ⊗ₘ a) ≫ eComp SSet.{0} Q P Q = eId SSet.{0} Q := by
  have toSSetObjEquiv_unitHom_app : ∀ {X : TopCat.{0}} (φ : 𝟙_ SSet.{0} ⟶ TopCat.toSSet.obj X)
      (n : SimplexCategoryᵒᵖ) (u : (𝟙_ SSet.{0}).obj n)
      (z : stdSimplex ℝ (Fin (n.unop.len + 1))),
      TopCat.toSSetObjEquiv X n (φ.app _ u) z = pointOfUnitHom φ :=
    fun {X} φ n u z => (congrArg (fun s => TopCat.toSSetObjEquiv X n s z)
      (NatTrans.naturality_apply φ (SimplexCategory.const n.unop ⦋0⦌ 0).op
        (SSet.yonedaEquiv (CartesianMonoidalCategory.toUnit Δ[0])))).trans
      (congrArg (TopCat.toSSetObjEquiv X (op ⦋0⦌) _) (Subsingleton.elim _ _))
  let z0 : stdSimplex ℝ (Fin 1) := ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩
  have hp : ∀ v, (pointOfUnitHom (X := (show VectInj from Q) ⟶[TopCat.{0}] (show VectInj from P))
      b).1 ((pointOfUnitHom (X := (show VectInj from P) ⟶[TopCat.{0}] (show VectInj from Q))
        a).1 v) = v := by
    intro v
    have e := congrArg (fun g : 𝟙_ SSet.{0} ⟶ (P ⟶[SSet.{0}] P) =>
      (TopCat.toSSetObjEquiv ((show VectInj from P) ⟶[TopCat.{0}] (show VectInj from P)) (op ⦋0⦌)
        (g.app (op ⦋0⦌) PUnit.unit) z0).1 v) h
    have hc := toSSetObjEquiv_tensorHom_eComp a b (op ⦋0⦌)
      ((λ_ (𝟙_ SSet.{0})).inv.app (op ⦋0⦌) PUnit.unit) z0
    rw [toSSetObjEquiv_unitHom_app, toSSetObjEquiv_unitHom_app] at hc
    exact (congrArg (fun f => f v) hc).symm.trans e
  ext n x
  apply (TopCat.toSSetObjEquiv _ n).injective
  ext z : 1
  apply Subtype.ext
  refine (toSSetObjEquiv_tensorHom_eComp b a n _ z).trans ?_
  rw [toSSetObjEquiv_unitHom_app, toSSetObjEquiv_unitHom_app]
  change _ = ContinuousLinearMap.id ℝ _
  exact ContinuousLinearMap.ext fun w =>
    (pointOfUnitHom (X := (show VectInj from Q) ⟶[TopCat.{0}] (show VectInj from P)) b).2 (hp _)

/-- In `Vectinj` either inverse law of a pair of points `a : P ↪ Q`, `b : Q ↪ P` gives the other:
`b ∘ a = id` if and only if `a ∘ b = id` (false once the hom-spaces hold all linear maps).
Catalogue: qt-def-tangential-structure. -/
theorem point_comp_eq_eId_comm {P Q : VectInj.Simplicial}
    (a : 𝟙_ SSet.{0} ⟶ (P ⟶[SSet.{0}] Q)) (b : 𝟙_ SSet.{0} ⟶ (Q ⟶[SSet.{0}] P)) :
    (λ_ _).inv ≫ (a ⊗ₘ b) ≫ eComp SSet.{0} P Q P = eId SSet.{0} P ↔
      (λ_ _).inv ≫ (b ⊗ₘ a) ≫ eComp SSet.{0} Q P Q = eId SSet.{0} Q :=
  ⟨point_comp_eq_eId_swap a b, point_comp_eq_eId_swap b a⟩

/-- The lift's law `inv_hom_id` is redundant: for a functor `F : E → τ` and transformations `hom`
from `F` composed with `τ → Vectinj` to `T` and `inv` back, both inverse laws at `X` hold if and
only if `hom` followed by `inv` is the identity at `X`; so (informally) `Lift` with `inv_hom_id`
deleted carries exactly the same data as `Lift`.
Catalogue: qt-def-tangential-structure-framing. -/
theorem lift_laws_iff_hom_inv_id (τ : TangentialStructure) {E : Type}
    [EnrichedCategory SSet.{0} E] {T : EnrichedFunctor SSet.{0} E VectInj.Simplicial}
    {F : EnrichedFunctor SSet.{0} E τ.carrier}
    (hom : GradedNatTrans (𝟙_ (Center SSet.{0})) (EnrichedFunctor.comp SSet.{0} F τ.toVectInj) T)
    (inv : GradedNatTrans (𝟙_ (Center SSet.{0})) T (EnrichedFunctor.comp SSet.{0} F τ.toVectInj))
    (X : E) :
    ((λ_ _).inv ≫ (hom.app X ⊗ₘ inv.app X) ≫ eComp SSet.{0} _ _ _ = eId SSet.{0} _ ∧
      (λ_ _).inv ≫ (inv.app X ⊗ₘ hom.app X) ≫ eComp SSet.{0} _ _ _ = eId SSet.{0} _) ↔
      (λ_ _).inv ≫ (hom.app X ⊗ₘ inv.app X) ≫ eComp SSet.{0} _ _ _ = eId SSet.{0} _ :=
  ⟨And.left, fun h => ⟨h, point_comp_eq_eId_swap _ _ h⟩⟩

/-- The lift's law `hom_inv_id` is redundant: for a functor `F : E → τ` and transformations `hom`
from `F` composed with `τ → Vectinj` to `T` and `inv` back, both inverse laws at `X` hold if and
only if `inv` followed by `hom` is the identity at `X`; so (informally) `Lift` with `hom_inv_id`
deleted carries exactly the same data as `Lift`.
Catalogue: qt-def-tangential-structure-framing. -/
theorem lift_laws_iff_inv_hom_id (τ : TangentialStructure) {E : Type}
    [EnrichedCategory SSet.{0} E] {T : EnrichedFunctor SSet.{0} E VectInj.Simplicial}
    {F : EnrichedFunctor SSet.{0} E τ.carrier}
    (hom : GradedNatTrans (𝟙_ (Center SSet.{0})) (EnrichedFunctor.comp SSet.{0} F τ.toVectInj) T)
    (inv : GradedNatTrans (𝟙_ (Center SSet.{0})) T (EnrichedFunctor.comp SSet.{0} F τ.toVectInj))
    (X : E) :
    ((λ_ _).inv ≫ (hom.app X ⊗ₘ inv.app X) ≫ eComp SSet.{0} _ _ _ = eId SSet.{0} _ ∧
      (λ_ _).inv ≫ (inv.app X ⊗ₘ hom.app X) ≫ eComp SSet.{0} _ _ _ = eId SSet.{0} _) ↔
      (λ_ _).inv ≫ (inv.app X ⊗ₘ hom.app X) ≫ eComp SSet.{0} _ _ _ = eId SSet.{0} _ :=
  ⟨And.right, fun h => ⟨point_comp_eq_eId_swap _ _ h, h⟩⟩

end TangentialStructure

namespace VectInj

/-- Every finite-dimensional real normed space `E` is continuously linearly equivalent to the space
of the object `ℝⁿ` of `Vectinj` with `n = finrank ℝ E`.
Catalogue: qt-def-tangential-structure. -/
theorem nonempty_continuousLinearEquiv_space (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    Nonempty (E ≃L[ℝ] (⟨Module.finrank ℝ E⟩ : VectInj).space) :=
  ⟨toEuclidean⟩

/-- `Vectinj` is a skeleton: every finite-dimensional real vector space, the zero space included,
is isomorphic to exactly one object. -/
theorem existsUnique_linearEquiv (E : Type) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] :
    ∃! V : VectInj, Nonempty (E ≃ₗ[ℝ] V.space) :=
  ⟨⟨Module.finrank ℝ E⟩, ⟨LinearEquiv.ofFinrankEq _ _ finrank_euclideanSpace_fin.symm⟩,
    fun _ ⟨e⟩ => congrArg VectInj.mk (finrank_euclideanSpace_fin.symm.trans e.finrank_eq.symm)⟩

/-- Two objects of `Vectinj` whose spaces are linearly equivalent have the same dimension (so the
object `ℝⁿ` is the only one for `E`).
Catalogue: qt-def-tangential-structure. -/
theorem dim_eq_of_linearEquiv {V W : VectInj} (e : V.space ≃ₗ[ℝ] W.space) : V.dim = W.dim :=
  finrank_euclideanSpace_fin.symm.trans (e.finrank_eq.trans finrank_euclideanSpace_fin)

/-- The spaces of two objects of `Vectinj` are continuously linearly equivalent if and only if the
objects have the same dimension.
Catalogue: qt-def-tangential-structure. -/
theorem nonempty_continuousLinearEquiv_iff {V W : VectInj} :
    Nonempty (V.space ≃L[ℝ] W.space) ↔ V.dim = W.dim :=
  ⟨fun ⟨e⟩ => dim_eq_of_linearEquiv e.toLinearEquiv, fun h => ⟨ContinuousLinearEquiv.ofFinrankEq
    (finrank_euclideanSpace_fin.trans (h.trans finrank_euclideanSpace_fin.symm))⟩⟩

/-- At the edge of the dimensions: the space `ℝ⁰` of `Vectinj` is not linearly equivalent to the
space `ℝ¹`.
Catalogue: qt-def-tangential-structure. -/
theorem not_nonempty_linearEquiv_zero_one :
    ¬ Nonempty ((⟨0⟩ : VectInj).space ≃ₗ[ℝ] (⟨1⟩ : VectInj).space) :=
  fun ⟨e⟩ => absurd (dim_eq_of_linearEquiv e) (by decide)

/-- Inside the domain: the space of the plane `ℝ²` is sent to the object `plane` itself (its
dimension is `2`), and it is continuously linearly equivalent to that object's space.
Catalogue: qt-def-tangential-structure. -/
theorem plane_finrank_obj :
    (⟨Module.finrank ℝ plane.space⟩ : VectInj) = plane ∧
      Nonempty (plane.space ≃L[ℝ] (⟨Module.finrank ℝ plane.space⟩ : VectInj).space) :=
  ⟨congrArg VectInj.mk finrank_plane_space, nonempty_continuousLinearEquiv_space _⟩

end VectInj

namespace TangentialStructure

/-- The one-object topological category whose endomorphism space is `ℝ_{>0}`, composition
being multiplication. -/
abbrev posRealEnriched : EnrichedCategory TopCat.{0} Unit where
  Hom _ _ := TopCat.of {x : ℝ // 0 < x}
  id _ := TopCat.ofHom ⟨fun _ => ⟨1, one_pos⟩, continuous_const⟩
  comp _ _ _ := TopCat.ofHom ⟨fun p => ⟨p.2.1 * p.1.1, mul_pos p.2.2 p.1.2⟩,
    ((continuous_subtype_val.comp continuous_snd).mul
      (continuous_subtype_val.comp continuous_fst)).subtype_mk _⟩
  id_comp _ _ := by ext x; exact mul_one x.1
  comp_id _ _ := by ext x; exact one_mul x.1
  assoc _ _ _ _ := by ext ⟨a, b, c⟩; exact (mul_assoc c.1 b.1 a.1).symm

/-- The topological functor from `posRealEnriched` to `Vectinj` sending the object to `ℝ¹`
and `x > 0` to `x • id`. -/
noncomputable def posRealScaleTop :
    @EnrichedFunctor TopCat.{0} _ _ Unit posRealEnriched VectInj _ :=
  letI := posRealEnriched
  { obj _ := ⟨1⟩
    map _ _ := TopCat.ofHom ⟨fun x => ⟨(x.1 : ℝ) • ContinuousLinearMap.id ℝ _, fun _ _ h =>
        smul_right_injective (EuclideanSpace ℝ (Fin 1)) x.2.ne' h⟩,
      (continuous_subtype_val.smul continuous_const).subtype_mk _⟩
    map_id _ := by ext x; exact Subtype.ext (one_smul ℝ _)
    map_comp _ _ _ := by
      ext p
      refine Subtype.ext (ContinuousLinearMap.ext fun v => ?_)
      change ((p.2.1 : ℝ) * p.1.1) • v = (p.2.1 : ℝ) • ((p.1.1 : ℝ) • v)
      rw [smul_smul] }

/-- The one-object simplicially enriched category `E` whose endomorphism object is the
singular complex `Sing ℝ_{>0}` (a Kan complex). -/
noncomputable abbrev posRealSimplicial :
    EnrichedCategory SSet.{0} (TransportEnrichment TopCat.toSSet.{0} Unit) :=
  letI := posRealEnriched
  inferInstance

/-- The functor `T : E → Vectinj` on the one-object `E` with endomorphism object `Sing ℝ_{>0}`:
the object goes to `ℝ¹` and `x > 0` to `x • id` (the transport of `posRealScaleTop` along `Sing`).
-/
noncomputable def posRealScale :
    @EnrichedFunctor SSet.{0} _ _ (TransportEnrichment TopCat.toSSet.{0} Unit) posRealSimplicial
      VectInj.Simplicial _ :=
  letI := posRealEnriched
  transportFunctor TopCat.toSSet.{0} posRealScaleTop

/-- `posRealScale` sends the object of `E` to `ℝ¹`.
Catalogue: qt-def-tangential-structure-framing. -/
theorem posRealScale_obj (X : TransportEnrichment TopCat.toSSet.{0} Unit) :
    @EnrichedFunctor.obj SSet.{0} _ _ _ posRealSimplicial _ _ posRealScale X = VectInj.mk 1 :=
  rfl

/-- The path `t ↦ x ^ t • id` from `id` to `x • id`, multiplicative in `x > 0`, as a
functor to the path object of `Vectinj` (topological level). -/
noncomputable def posRealPowTop :
    @EnrichedFunctor TopCat.{0} _ _ Unit posRealEnriched VectInj.PathObj _ :=
  letI := posRealEnriched
  { obj _ := ⟨⟨1⟩⟩
    map _ _ := TopCat.ofHom (ContinuousMap.curry
      ⟨fun p : {x : ℝ // 0 < x} × unitInterval =>
        (⟨(p.1.1 ^ (p.2 : ℝ)) • ContinuousLinearMap.id ℝ _, fun _ _ h =>
          smul_right_injective (EuclideanSpace ℝ (Fin 1)) (Real.rpow_pos_of_pos p.1.2 _).ne' h⟩ :
          {f : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) // Function.Injective f}),
        (((continuous_subtype_val.comp continuous_fst).rpow
          (continuous_subtype_val.comp continuous_snd) fun p => Or.inl p.1.2.ne').smul
            continuous_const).subtype_mk _⟩)
    map_id _ := by
      ext x : 1
      refine ContinuousMap.ext fun t => Subtype.ext ?_
      change (1 : ℝ) ^ (t : ℝ) • ContinuousLinearMap.id ℝ _ = ContinuousLinearMap.id ℝ _
      rw [Real.one_rpow, one_smul]
    map_comp _ _ _ := by
      ext p : 1
      refine ContinuousMap.ext fun t => Subtype.ext (ContinuousLinearMap.ext fun v => ?_)
      change ((p.2.1 : ℝ) * p.1.1) ^ (t : ℝ) • v =
        (p.2.1 : ℝ) ^ (t : ℝ) • ((p.1.1 : ℝ) ^ (t : ℝ) • v)
      rw [smul_smul, Real.mul_rpow p.2.2.le p.1.2.le] }

/-- The functor from `E` to the point. -/
noncomputable def posRealToPoint :
    @EnrichedFunctor SSet.{0} _ _ (TransportEnrichment TopCat.toSSet.{0} Unit) posRealSimplicial
      (framed 1).carrier _ :=
  letI := posRealEnriched
  { obj _ := ()
    map _ _ := CartesianMonoidalCategory.toUnit _
    map_id _ := CartesianMonoidalCategory.toUnit_unique _ _
    map_comp _ _ _ := CartesianMonoidalCategory.toUnit_unique _ _ }

/-- The functor `posRealScale` (the object to `ℝ¹`, `x > 0` to `x • id`, on the one-object `E`
with contractible endomorphism space `ℝ_{>0}`) is `1`-framed: the homotopy `t ↦ xᵗ • id` joins
it to the constant functor. No strict lift exists, as the point only gives the identity.
Catalogue: qt-def-tangential-structure-framing. -/
theorem nonempty_lift_framed_one_posRealScale :
    Nonempty (@Lift (framed 1) (TransportEnrichment TopCat.toSSet.{0} Unit) posRealSimplicial
      posRealScale) := by
  let := posRealEnriched
  let H : EnrichedFunctor SSet.{0} (TransportEnrichment TopCat.toSSet.{0} Unit)
      VectInj.PathObj.Simplicial :=
    transportFunctor TopCat.toSSet.{0} posRealPowTop
  have e₁ : ∀ X Y, (EnrichedFunctor.comp SSet.{0} H (VectInj.PathObj.eval 1)).map X Y =
      posRealScale.map X Y := by
    intro X Y
    change TopCat.toSSet.map (posRealPowTop.map _ _) ≫
      TopCat.toSSet.map ((VectInj.PathObj.evalTop 1).map _ _) =
      TopCat.toSSet.map (posRealScaleTop.map _ _)
    rw [← Functor.map_comp]
    congr 1
    ext x : 1
    refine Subtype.ext ?_
    change (x.1 : ℝ) ^ ((1 : unitInterval) : ℝ) • ContinuousLinearMap.id ℝ _ = _
    rw [Set.Icc.coe_one, Real.rpow_one]
    rfl
  have e₂ : ∀ X Y, (EnrichedFunctor.comp SSet.{0}
      (EnrichedFunctor.id SSet.{0} (TransportEnrichment TopCat.toSSet.{0} Unit))
      posRealScale).map X Y = posRealScale.map X Y := fun _ _ => Category.id_comp _
  refine ⟨{
    source := TransportEnrichment TopCat.toSSet.{0} Unit
    proj := EnrichedFunctor.id SSet.{0} _
    isDwyerKanEquivalence_proj := isDwyerKanEquivalence_id
    functor := posRealToPoint
    homotopy := H
    homotopy_zero := ?_
    hom :=
      { app X := eId SSet.{0} (posRealScale.obj X)
        naturality X Y := ?_ }
    inv :=
      { app X := eId SSet.{0} (posRealScale.obj X)
        naturality X Y := ?_ }
    hom_inv_id := fun _ => leftUnitor_inv_eId_tensorHom_eId_eComp _
    inv_hom_id := fun _ => leftUnitor_inv_eId_tensorHom_eId_eComp _ }⟩
  · simp only [EnrichedFunctor.comp]
    congr 1
    funext X Y
    ext n x
    apply (TopCat.toSSetObjEquiv ((⟨1⟩ : VectInj) ⟶[TopCat.{0}] ⟨1⟩) n).injective
    ext z : 1
    refine Subtype.ext ?_
    change ((TopCat.toSSetObjEquiv (TopCat.of {x : ℝ // 0 < x}) n x z).1 : ℝ) ^
      ((0 : unitInterval) : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) =
      ContinuousLinearMap.id ℝ _
    rw [Set.Icc.coe_zero, Real.rpow_zero, one_smul]
  · erw [e₁, e₂]
    exact (unitBraiding_tensorHom_eId_eComp _).trans (eId_tensorHom_eComp _).symm
  · erw [e₁, e₂]
    exact (unitBraiding_tensorHom_eId_eComp _).trans (eId_tensorHom_eComp _).symm

/-- The identity of `Vectinj` is not `1`-framed, even up to homotopy: the loop `-1` of `ℝ¹`
reverses orientation, while the point has only the identity. -/
theorem isEmpty_lift_framed_one_id :
    IsEmpty ((framed 1).Lift (EnrichedFunctor.id SSet.{0} VectInj.Simplicial)) := by
  refine ⟨fun L => ?_⟩
  let X₀ : VectInj.Simplicial := show VectInj.Simplicial from VectInj.mk 1
  let m : {f : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) // Function.Injective f} :=
    ⟨-ContinuousLinearMap.id ℝ _, fun x y h => neg_injective (by simpa using h)⟩
  have h := L.vertexPos (fun a γ => ?_) X₀ (fun X hX => congrArg VectInj.mk hX)
    ((TopCat.toSSetObjEquiv ((⟨1⟩ : VectInj) ⟶[TopCat.{0}] ⟨1⟩) (op ⦋0⦌)).symm
      (ContinuousMap.const _ m))
  · change 0 < LinearMap.det (-(LinearMap.id : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] _)) at h
    rw [← neg_one_smul ℝ (LinearMap.id : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] _), LinearMap.det_smul,
      finrank_euclideanSpace_fin, pow_one, LinearMap.det_id] at h
    norm_num at h
  · change 0 < LinearMap.det (LinearMap.id : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] _)
    simp

end TangentialStructure

namespace VectInj

/-- A morphism of the path object is a path, not a single map: `t ↦ (1 + t) • id` starts at the
identity of `ℝ¹` and ends at `2 • id`, and the two ends differ. -/
theorem exists_path_eval_ne :
    ∃ γ : C(unitInterval, {f : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) //
        Function.Injective f}),
      (PathObj.evalTop 0).map ⟨⟨1⟩⟩ ⟨⟨1⟩⟩ γ ≠ (PathObj.evalTop 1).map ⟨⟨1⟩⟩ ⟨⟨1⟩⟩ γ := by
  refine ⟨⟨fun t => ⟨(1 + (t : ℝ)) • ContinuousLinearMap.id ℝ _, fun _ _ h =>
      smul_right_injective (EuclideanSpace ℝ (Fin 1))
        (by linarith [t.2.1] : (0 : ℝ) < 1 + t).ne' h⟩,
      Continuous.subtype_mk (by fun_prop) _⟩, fun h => ?_⟩
  have h' := congrArg (fun f : {f : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) //
    Function.Injective f} => f.1 (EuclideanSpace.single 0 1) 0) h
  change ((1 + ((0 : unitInterval) : ℝ)) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 =
    ((1 + ((1 : unitInterval) : ℝ)) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 at h'
  simp at h'

/-- Paths compose pointwise: at every time the composite is the composite of the values. -/
theorem pathObj_comp_eval {U V W : PathObj} (p : U ⟶[TopCat.{0}] V) (q : V ⟶[TopCat.{0}] W)
    (t : unitInterval) :
    (show {f : U.obj.space →L[ℝ] W.obj.space // Function.Injective f} from
      (show C(unitInterval, _) from eComp TopCat.{0} U V W (p, q)) t).1 =
      ((show C(unitInterval, {f : V.obj.space →L[ℝ] W.obj.space // Function.Injective f}) from q)
        t).1.comp
      ((show C(unitInterval, {f : U.obj.space →L[ℝ] V.obj.space // Function.Injective f}) from p)
        t).1 :=
  rfl

namespace PathObj

open scoped unitInterval

/-- Paths slide along the interval to their values at a time, so a path is homotopic to the
constant path there, continuously in the path. -/
theorem homotopic_const_comp_eval (X : Type) [TopologicalSpace X] (t : I) :
    ((⟨ContinuousMap.const I, ContinuousMap.continuous_const'⟩ : C(X, C(I, X))).comp
      ⟨fun γ => γ t, continuous_eval_const t⟩).Homotopic (.id C(I, X)) := by
  let slide (s u : I) : I := Set.projIcc (0 : ℝ) 1 zero_le_one (t + s * (u - t))
  have h₀ (u : I) : slide 0 u = t := by
    simp only [slide, Set.Icc.coe_zero, zero_mul, add_zero]
    exact Set.projIcc_val _ t
  have h₁ (u : I) : slide 1 u = u := by
    simp only [slide, Set.Icc.coe_one, one_mul, add_sub_cancel]
    exact Set.projIcc_val _ u
  exact ⟨{
    toContinuousMap := ContinuousMap.curry ⟨fun x : (I × C(I, X)) × I => x.1.2 (slide x.1.1 x.2),
      continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk
        ((continuous_projIcc (h := zero_le_one)).comp (by fun_prop)))⟩
    map_zero_left := fun γ => by ext u; exact congrArg γ (h₀ u)
    map_one_left := fun γ => by ext u; exact congrArg γ (h₁ u) }⟩

/-- Two linear injections are the two ends of a morphism of `Vectinj^I` exactly when they lie in
one path component of the space of linear injections. -/
theorem exists_ends_iff_joined (V W : PathObj) (f g : V.obj ⟶[TopCat.{0}] W.obj) :
    (∃ γ : V ⟶[TopCat.{0}] W, (evalTop 0).map V W γ = f ∧ (evalTop 1).map V W γ = g) ↔
      Joined f g :=
  ⟨fun ⟨γ, h₀, h₁⟩ => ⟨{ toContinuousMap := γ, source' := h₀, target' := h₁ }⟩,
    fun ⟨p⟩ => ⟨p.toContinuousMap, p.source, p.target⟩⟩

/-- The space of paths of linear injections is homotopy equivalent to the space of linear
injections, by the value at any time. -/
theorem isHomotopyEquiv_evalTop (t : I) (V W : PathObj) :
    ((evalTop t).map V W).hom.IsHomotopyEquiv :=
  ⟨_, homotopic_const_comp_eval _ t, .refl _⟩

/-- The values at a time give an equivalence of ∞-categories `Vectinj^I → Vectinj`. -/
theorem isDwyerKanEquivalence_eval (t : I) :
    (eval t : EnrichedFunctor SSet.{0} (TransportEnrichment TopCat.toSSet.{0} PathObj)
      VectInj.Simplicial).IsDwyerKanEquivalence where
  essSurj := ⟨fun X => ⟨(⟨X⟩ : PathObj), ⟨Iso.refl _⟩⟩⟩
  isWeakEquivalence V W := (SSet.Ulift.isWeakEquivalence_iff_higherCat _).2
    (CobordismProgram.Realization.isWeakEquivalence_toSSet_map_of_isHomotopyEquiv _
      (isHomotopyEquiv_evalTop t V W))

/-- The constant paths give an equivalence of ∞-categories `Vectinj → Vectinj^I`. -/
theorem isDwyerKanEquivalence_const :
    (const : EnrichedFunctor SSet.{0} VectInj.Simplicial
      (TransportEnrichment TopCat.toSSet.{0} PathObj)).IsDwyerKanEquivalence where
  essSurj := ⟨fun X => ⟨(show PathObj from X).obj, ⟨Iso.refl _⟩⟩⟩
  isWeakEquivalence _ _ := (SSet.Ulift.isWeakEquivalence_iff_higherCat _).2
    (CobordismProgram.Realization.isWeakEquivalence_toSSet_map_of_isHomotopyEquiv _
      ⟨_, .refl _, homotopic_const_comp_eval _ 0⟩)

end PathObj

end VectInj

end
