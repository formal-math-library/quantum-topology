import Mathlib.Topology.Category.DeltaGenerated
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty


universe u

open CategoryTheory Topology unitInterval MorphismProperty

namespace DeltaGeneratedQuillen


theorem deltaGeneratedSpace_of_retract {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [DeltaGeneratedSpace Y] (r : C(Y, Z)) (s : C(Z, Y)) (h : ∀ z, r (s z) = z) :
    DeltaGeneratedSpace Z :=
  (IsQuotientMap.of_inverse s.continuous r.continuous h).isGeneratedBy

noncomputable def clamp : C(ℝ, I) := ⟨Set.projIcc 0 1 zero_le_one, continuous_projIcc⟩

theorem clamp_val (t : I) : clamp (t : ℝ) = t := Set.projIcc_val zero_le_one t

instance deltaGeneratedSpace_cube (n : ℕ) : DeltaGeneratedSpace (I^(Fin n)) :=
  deltaGeneratedSpace_of_retract (Y := Fin n → ℝ)
    ⟨fun x i => clamp (x i), by fun_prop⟩ ⟨fun c i => (c i : ℝ), by fun_prop⟩
    fun c => funext fun i => clamp_val (c i)

instance deltaGeneratedSpace_cubeProd (n : ℕ) : DeltaGeneratedSpace ((I^(Fin n)) × I) :=
  deltaGeneratedSpace_of_retract (Y := Fin (n + 1) → ℝ)
    ⟨fun x => (fun i => clamp (x i.castSucc), clamp (x (Fin.last n))), by fun_prop⟩
    ⟨fun p => Fin.snoc (α := fun _ => ℝ) (fun i => (p.1 i : ℝ)) (p.2 : ℝ), by fun_prop⟩
    fun p => Prod.ext
      (funext fun i => by simp only [ContinuousMap.coe_mk, Fin.snoc_castSucc, clamp_val])
      (by simp only [ContinuousMap.coe_mk, Fin.snoc_last, clamp_val])

def endpoint (ε : Bool) : I := if ε then 1 else 0

def faceMap (n : ℕ) : (Σ _ : Fin n × Bool, I^(Fin n)) → Cube.boundary (Fin n) :=
  fun p => ⟨Function.update p.2 p.1.1 (endpoint p.1.2), p.1.1, by
    rw [Function.update_self]
    cases p.1.2
    · exact Or.inl rfl
    · exact Or.inr rfl⟩

theorem continuous_faceMap (n : ℕ) : Continuous (faceMap n) :=
  continuous_sigma fun q => Continuous.subtype_mk
    (continuous_id.update q.1 (continuous_const (y := endpoint q.2))) _

theorem surjective_faceMap (n : ℕ) : Function.Surjective (faceMap n) := by
  rintro ⟨b, i, hi⟩
  refine ⟨⟨(i, decide (b i = 1)), b⟩, Subtype.ext ?_⟩
  change Function.update b i (endpoint (decide (b i = 1))) = b
  rcases hi with h | h
  · have h1 : b i ≠ 1 := fun h' => zero_ne_one (congrArg Subtype.val (h.symm.trans h'))
    rw [decide_eq_false h1]
    exact Function.update_eq_self_iff.2 h.symm
  · rw [decide_eq_true h]
    exact Function.update_eq_self_iff.2 h.symm

instance deltaGeneratedSpace_boundary (n : ℕ) : DeltaGeneratedSpace (Cube.boundary (Fin n)) :=
  (IsClosedMap.isQuotientMap ((continuous_faceMap n).isClosedMap) (continuous_faceMap n)
    (surjective_faceMap n)).isGeneratedBy

theorem isClosed_boundary (n : ℕ) : IsClosed (Cube.boundary (Fin n)) := by
  have : Cube.boundary (Fin n) = ⋃ i, ({y : I^(Fin n) | y i = 0} ∪ {y | y i = 1}) :=
    Set.ext fun y => by
      simp only [Cube.boundary, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_union]
  rw [this]
  exact isClosed_iUnion_of_finite fun i =>
    (isClosed_eq (continuous_apply i) continuous_const).union
      (isClosed_eq (continuous_apply i) continuous_const)

instance compactSpace_boundary (n : ℕ) : CompactSpace (Cube.boundary (Fin n)) :=
  isCompact_iff_compactSpace.mp (isClosed_boundary n).isCompact

instance deltaGeneratedSpace_unitInterval : DeltaGeneratedSpace I :=
  deltaGeneratedSpace_of_retract (Y := I^(Fin 1))
    ⟨_, (Homeomorph.funUnique (Fin 1) I).continuous⟩
    ⟨_, (Homeomorph.funUnique (Fin 1) I).symm.continuous⟩
    (Homeomorph.funUnique (Fin 1) I).apply_symm_apply

instance deltaGeneratedSpace_ulift (K : Type*) [TopologicalSpace K] [DeltaGeneratedSpace K] :
    DeltaGeneratedSpace (ULift.{u} K) :=
  deltaGeneratedSpace_of_retract (Y := K) ⟨_, Homeomorph.ulift.{u}.symm.continuous⟩
    ⟨_, Homeomorph.ulift.continuous⟩ Homeomorph.ulift.symm_apply_apply


noncomputable abbrev d (X : Type) [TopologicalSpace X] : DeltaGenerated.{u} :=
  TopCat.toDeltaGenerated.obj (TopCat.of (ULift.{u} X))

noncomputable def dMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    d.{u} X ⟶ d.{u} Y :=
  TopCat.toDeltaGenerated.map (TopCat.ofHom
    ⟨fun x => ULift.up (f x.down), by fun_prop⟩)

noncomputable def dPt {K : Type} [TopologicalSpace K] (k : K) : (d.{u} K : Type u) :=
  (WithGeneratedByTopology.equiv (X := fun n ↦ Fin n → ℝ)).symm (ULift.up k)

noncomputable def homEquiv (K : Type) [TopologicalSpace K] [DeltaGeneratedSpace K]
    (X : DeltaGenerated.{u}) : (d.{u} K ⟶ X) ≃ C(K, X) where
  toFun φ := ⟨fun k => φ.hom.hom (dPt k),
    φ.hom.hom.continuous.comp ((IsGeneratedBy.homeomorph (X := fun n ↦ Fin n → ℝ)
      (Y := ULift.{u} K)).symm.continuous.comp continuous_uliftUp)⟩
  invFun f := ObjectProperty.homMk (TopCat.ofHom ⟨fun x => f (WithGeneratedByTopology.equiv x).down,
    f.continuous.comp (continuous_uliftDown.comp WithGeneratedByTopology.continuous_equiv)⟩)
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def dHomeo (K : Type) [TopologicalSpace K] [DeltaGeneratedSpace K] :
    (d.{u} K : Type u) ≃ₜ K :=
  (IsGeneratedBy.homeomorph (X := fun n ↦ Fin n → ℝ) (Y := ULift.{u} K)).trans Homeomorph.ulift

instance compactSpace_d (K : Type) [TopologicalSpace K] [DeltaGeneratedSpace K]
    [CompactSpace K] : CompactSpace (d.{u} K : Type u) :=
  (dHomeo.{u} K).symm.compactSpace

instance t2Space_d (K : Type) [TopologicalSpace K] [DeltaGeneratedSpace K] [T2Space K] :
    T2Space (d.{u} K : Type u) :=
  (dHomeo.{u} K).symm.t2Space

theorem homEquiv_apply (K : Type) [TopologicalSpace K] [DeltaGeneratedSpace K]
    {X : DeltaGenerated.{u}} (φ : d.{u} K ⟶ X) (k : K) : homEquiv K X φ k = φ.hom.hom (dPt k) :=
  rfl

theorem homEquiv_comp (K : Type) [TopologicalSpace K] [DeltaGeneratedSpace K]
    {X Y : DeltaGenerated.{u}} (φ : d.{u} K ⟶ X) (p : X ⟶ Y) :
    homEquiv K Y (φ ≫ p) = p.hom.hom.comp (homEquiv K X φ) :=
  rfl

theorem homEquiv_dMap_comp {K L : Type} [TopologicalSpace K] [DeltaGeneratedSpace K]
    [TopologicalSpace L] [DeltaGeneratedSpace L] (f : C(K, L)) {X : DeltaGenerated.{u}}
    (φ : d.{u} L ⟶ X) : homEquiv K X (dMap f ≫ φ) = (homEquiv L X φ).comp f :=
  rfl


noncomputable def bdryIncl (n : ℕ) : d.{u} (Cube.boundary (Fin n)) ⟶ d.{u} (I^(Fin n)) :=
  dMap ⟨Subtype.val, continuous_subtype_val⟩

def cubeZero (n : ℕ) : C(I^(Fin n), (I^(Fin n)) × I) := ⟨fun c => (c, 0), by fun_prop⟩

noncomputable def cubeIncl (n : ℕ) : d.{u} (I^(Fin n)) ⟶ d.{u} ((I^(Fin n)) × I) :=
  dMap (cubeZero n)

theorem homEquiv_cubeIncl_comp (n : ℕ) {X : DeltaGenerated.{u}}
    (φ : d.{u} ((I^(Fin n)) × I) ⟶ X) :
    homEquiv (I^(Fin n)) X (cubeIncl n ≫ φ) = (homEquiv _ X φ).comp (cubeZero n) :=
  rfl

theorem homEquiv_bdryIncl_comp (n : ℕ) {X : DeltaGenerated.{u}} (φ : d.{u} (I^(Fin n)) ⟶ X) :
    homEquiv (Cube.boundary (Fin n)) X (bdryIncl n ≫ φ) =
      (homEquiv _ X φ).comp ⟨Subtype.val, continuous_subtype_val⟩ :=
  rfl

noncomputable def Igen : MorphismProperty DeltaGenerated.{u} := ofHoms fun n : ℕ => bdryIncl.{u} n

noncomputable def Jgen : MorphismProperty DeltaGenerated.{u} := ofHoms fun n : ℕ => cubeIncl.{u} n


def IsSerreFibration {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (p : C(X, Y)) :
    Prop :=
  ∀ (n : ℕ) (g : C(I^(Fin n), X)) (H : C((I^(Fin n)) × I, Y)),
    (∀ c, H (c, 0) = p (g c)) →
      ∃ G : C((I^(Fin n)) × I, X), (∀ c, G (c, 0) = g c) ∧ p.comp G = H

theorem jgen_rlp_of_isSerreFibration {X Y : DeltaGenerated.{u}} (p : X ⟶ Y)
    (hp : IsSerreFibration p.hom.hom) : Jgen.{u}.rlp p := by
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {t b} sq => ?_⟩
  have hw := congrArg (homEquiv (I^(Fin n)) _) sq.w
  rw [homEquiv_comp, homEquiv_cubeIncl_comp] at hw
  obtain ⟨G, hG0, hG⟩ := hp n (homEquiv _ _ t) (homEquiv _ _ b)
    (fun c => (DFunLike.congr_fun hw c).symm)
  refine ⟨⟨{ l := (homEquiv _ _).symm G, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply (homEquiv _ _).injective
    rw [homEquiv_cubeIncl_comp, Equiv.apply_symm_apply]
    exact ContinuousMap.ext hG0
  · apply (homEquiv _ _).injective
    rw [homEquiv_comp, Equiv.apply_symm_apply]
    exact hG

theorem isSerreFibration_of_jgen_rlp {X Y : DeltaGenerated.{u}} (p : X ⟶ Y)
    (hp : Jgen.{u}.rlp p) : IsSerreFibration p.hom.hom := by
  intro n g H hH
  have sq : CommSq ((homEquiv _ X).symm g) (cubeIncl.{u} n) p ((homEquiv _ Y).symm H) := ⟨by
    apply (homEquiv _ Y).injective
    rw [homEquiv_comp, homEquiv_cubeIncl_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact ContinuousMap.ext fun c => (hH c).symm⟩
  obtain ⟨l⟩ := ((hp _ (ofHoms.mk n)).sq_hasLift sq).exists_lift
  refine ⟨homEquiv _ X l.l, fun c => ?_, ?_⟩
  · have h0 := congrArg (homEquiv _ X) l.fac_left
    rw [homEquiv_cubeIncl_comp, Equiv.apply_symm_apply] at h0
    exact DFunLike.congr_fun h0 c
  · have h1 := congrArg (homEquiv _ Y) l.fac_right
    rw [homEquiv_comp, Equiv.apply_symm_apply] at h1
    exact h1

theorem jgen_rlp_iff {X Y : DeltaGenerated.{u}} (p : X ⟶ Y) :
    Jgen.{u}.rlp p ↔ IsSerreFibration p.hom.hom :=
  ⟨isSerreFibration_of_jgen_rlp p, jgen_rlp_of_isSerreFibration p⟩

end DeltaGeneratedQuillen
