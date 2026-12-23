import Canon.TangleGeneral.Continuous.Proofs.Model
import Canon.TangleGeneral.Labels.Proofs.Exhaustion.Trimmed
import Canon.TangleGeneral.Labels.Proofs.MemberPoint

/-!
# Exhaustion of the labels in smooth families

The families of labelled tangles whose labels lie over one member of a directed family of sets
form a model of families, as smoothing keeps the points of the labels.  When the sets are an open
cover, its continuous families include into all by weak equivalences, hence so do its smooth ones.

## Main definitions

* `TangleGeneral.Labels.LabelsIn U v`: the labels of a family lie over one of the sets.
* `TangleGeneral.Labels.coverModel π U hdir K`: the model.

## Main results

* `TangleGeneral.Labels.isWeakEquivalence_coverSmooth`: exhaustion for smooth families.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherBord HigherTangle
open TangleGeneral.Continuous
open scoped unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Labels

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {K : Fin (k + n) → ℕ} {ι : Type*}

/-- The labels of a family lie over one of the sets. -/
def LabelsIn {P : Type} {π : C(X, Plane k n)} (U : ι → Set X) (v : P → TangMember π K) : Prop :=
  ∃ j, ∀ s e z, (v s).label e = some z → z.1.1 ∈ U j

variable (π : C(X, Plane k n)) (U : ι → Set X)

/-- A smoothing of a family with labels over a set keeps them there. -/
theorem exists_tangSmoothing_labels {l : ℕ} (F : Finset (Fin (l + 1)))
    (v : ExtSimplex l → TangMember π K) (hv : IsTangFamily v)
    (hr : IsRoomyFamily fun s ↦ (v s).base) (hF : IsSmoothOnFaces n F fun s ↦ (v s).base)
    {S : Set X} (hS : ∀ s e z, (v s).label e = some z → z.1.1 ∈ S) :
    ∃ W : ExtSimplex l × I → TangMember π K,
      (IsTangFamily W ∧ ∀ s e z, (W s).label e = some z → z.1.1 ∈ S) ∧
      (∀ s, W (s, 0) = v s) ∧
      (∃ p : StablePBordTuple n (k + n) 1 K l,
        p.toFamily.member = fun s ↦ (W (s, 1)).base) ∧
      IsRoomyFamily (fun s ↦ (W (s, 1)).base) ∧
      ∀ j ∈ F, ∀ (s : ExtSimplex l) (t : I), s.1 j = 0 → W (s, t) = v s := by
  obtain ⟨v', hv', hvv⟩ := exists_eq_mapPoint_val hv hS
  have hbase : (fun s ↦ (v' s).base) = fun s ↦ (v s).base :=
    funext fun s ↦ congrArg TangMember.base (hvv s)
  obtain ⟨W, hW, h0, hs, hr', hF'⟩ :=
    exists_tangSmoothing F v' hv' (hbase ▸ hr) (hbase ▸ hF)
  let φ : TangMember (π.restrict S) K → TangMember π K :=
    mapPoint ⟨Subtype.val, continuous_subtype_val⟩ fun _ ↦ rfl
  refine ⟨fun s ↦ φ (W s),
    ⟨isTangFamily_mapPoint _ _ hW, fun s e z hz ↦ ?_⟩,
    fun s ↦ (congrArg φ (h0 s)).trans (hvv s), hs, hr',
    fun j hj s t ht ↦ (congrArg φ (hF' j hj s t ht)).trans (hvv s)⟩
  obtain ⟨x, hx⟩ := mem_range_of_mem_label_mapPoint hz
  exact hx ▸ x.2

variable [Nonempty ι] (hdir : Directed (· ⊆ ·) U)

/-- **The model of families with labels over one of the sets.** -/
def coverModel (K : Fin (k + n) → ℕ) : FamilyModel where
  Member := TangMember π K
  IsFamily v := IsTangFamily v ∧ LabelsIn U v
  isFamily_comp hv φ := ⟨hv.1.comp φ, hv.2.imp fun _ h s ↦ h (φ s)⟩
  isFamily_glue C hC hcov hv := by
    refine ⟨IsTangFamily.of_closedCover C hC hcov fun j ↦ (hv j).1, ?_⟩
    choose i hi using fun j ↦ (hv j).2
    obtain ⟨i₀, hi₀⟩ := hdir.finite_le i
    refine ⟨i₀, fun s e z hz ↦ ?_⟩
    obtain ⟨j, hj⟩ := hcov s
    exact hi₀ j (hi j ⟨s, hj⟩ e z hz)
  IsSmooth v := (tangModel π K).IsSmooth v ∧ LabelsIn U v
  isFamily_of_isSmooth hv := ⟨hv.1.1, hv.2⟩
  isSmooth_comp hv f := ⟨(tangModel π K).isSmooth_comp hv.1 f, hv.2.imp fun _ h _ ↦ h _⟩
  IsRoomy v := IsRoomyFamily fun s ↦ (v s).base
  isRoomy_comp hv φ := hv.comp φ
  isRoomy_glue C hC hcov hv := IsRoomyFamily.of_closedCover C hC hcov hv
  shrink := TangMember.shrink
  shrink_zero μ := TangMember.ext (FamilyMember.shrink_zero μ.base) rfl
  isFamily_shrink hv θ := ⟨hv.1.shrink θ, hv.2⟩
  isSmooth_shrink hv c := ⟨(tangModel π K).isSmooth_shrink hv.1 c, hv.2⟩
  isRoomy_shrink_one hv := hv.1.isMemberFamily.isRoomyFamily_shrink_one
  isRoomy_shrink hv hr θ := hv.1.isMemberFamily.isRoomyFamily_shrink hr θ
  exists_smoothing {_ v} F hv hr hF := by
    obtain ⟨j, hj⟩ := hv.2
    obtain ⟨W, hW, h0, hs, hr', hF'⟩ := exists_tangSmoothing_labels π F v hv.1 hr
      (fun i hi l' f hf ↦ (hF i hi l' f hf).1.2) hj
    exact ⟨W, ⟨hW.1, j, hW.2⟩, h0,
      ⟨⟨hW.1.comp ⟨fun s ↦ (s, 1), by fun_prop⟩, hs⟩, j, fun s ↦ hW.2 (s, 1)⟩, hr', hF'⟩

/-- The smooth families with labels over one of the sets, among all smooth families. -/
def coverSmooth (K : Fin (k + n) → ℕ) : (tangModel π K).smooth.Subcomplex where
  obj _ := {v | LabelsIn U v.1}
  map _ _ := fun hv ↦ hv.imp fun _ h _ ↦ h _

include hdir in
/-- **Exhaustion for smooth families.** For a directed open cover of the label space the smooth
families with labels over one of its members include into all by a weak equivalence. -/
theorem isWeakEquivalence_coverSmooth (hU : ∀ j, IsOpen (U j)) (hcov : ⋃ j, U j = univ)
    (d : (Fin (k + n) → SimplexCategory)ᵒᵖ) :
    Canon.IsWeakEquivalence (coverSmooth π U fun i ↦ (d.unop i).len).ι := by
  let K := fun i ↦ (d.unop i).len
  let M := coverModel π U hdir K
  let a : M.smooth ⟶ (coverSmooth π U K : SSet.{0}) :=
    { app := fun L ↦ ↾fun v ↦ ⟨⟨v.1, v.2.1⟩, v.2.2⟩ }
  let b : M.cont ⟶
      ((Local.Sub.iUnion fun j ↦ memberLabelSub π (U j)).set d : SSet.{0}) :=
    { app := fun L ↦ ↾fun v ↦ ⟨⟨v.1, v.2.1⟩, v.2.2⟩ }
  have : IsIso a := ⟨{ app := fun L ↦ ↾fun v ↦ ⟨v.1.1, v.1.2, v.2⟩ }, rfl, rfl⟩
  have : IsIso b := ⟨{ app := fun L ↦ ↾fun v ↦ ⟨v.1.1, v.1.2, v.2⟩ }, rfl, rfl⟩
  have h : Canon.IsWeakEquivalence ((a ≫ (coverSmooth π U K).ι) ≫ (tangModel π K).restrict) :=
    show Canon.IsWeakEquivalence
        (M.restrict ≫ b ≫ (Local.Sub.iUnion fun j ↦ memberLabelSub π (U j)).ι.app d) from
      M.isWeakEquivalence_restrict.comp ((Canon.IsWeakEquivalence.of_isIso b).comp
        (isWeakEquivalence_iUnion_memberLabelSub π hU hdir hcov d))
  exact (Canon.IsWeakEquivalence.comp_iff_right (Canon.IsWeakEquivalence.of_isIso a)).1
    ((Canon.IsWeakEquivalence.comp_iff_left (tangModel π K).isWeakEquivalence_restrict).1 h)

end TangleGeneral.Labels
