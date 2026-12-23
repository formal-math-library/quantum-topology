import Canon.Other.Proofs.Lemmas.Topology.CocycleHom
import Canon.Other.Proofs.Lemmas.Topology.CollarHom
import Mathlib.Analysis.Convex.Contractible
import Mathlib.GroupTheory.PushoutI
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Spaces glued along a seam that injects on fundamental groups

Values in the amalgam of the groups of two open sets show that, when the group of their overlap
injects into both, so do both groups into that of the union. A closed piece of a space cut along a
collared seam is a retract of its union with the collar, so the same holds for the two closed
pieces.

## Main results

* `Canon.homotopic_of_homotopic_of_two_open`
* `Canon.homotopic_of_homotopic_of_seam`: the closed pieces
* `Canon.homotopic_of_homotopic_seam`: the seam itself
-/

noncomputable section

open Set Topology
open scoped unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk)

namespace Canon

variable {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
  (hloc : ∀ U : Set X, IsOpen U → ∀ x : U, ∃ V ∈ 𝓝 x,
    ∀ (a : U) (l : Path a a), (∀ t, l t ∈ V) → l.Homotopic (Path.refl a))

include hloc in
/-- If the group of the overlap of two path connected open sets injects into the groups of both,
then paths of one of them that are homotopic in the union are homotopic in it. -/
theorem homotopic_of_homotopic_of_two_open {A B : Set X} (hA : IsOpen A) (hB : IsOpen B)
    (hu : A ∪ B = univ) [PathConnectedSpace A] [PathConnectedSpace B]
    [PathConnectedSpace ↑(A ∩ B)] (x₀ : ↑(A ∩ B))
    (hiA : Function.Injective
      (FundamentalGroup.map (ContinuousMap.inclusion (inter_subset_left : A ∩ B ⊆ A)) x₀))
    (hiB : Function.Injective
      (FundamentalGroup.map (ContinuousMap.inclusion (inter_subset_right : A ∩ B ⊆ B)) x₀))
    {a b : A} (γ δ : Path a b)
    (h : (γ.map continuous_subtype_val).Homotopic (δ.map continuous_subtype_val)) :
    γ.Homotopic δ := by
  classical
  let U : Bool → Set X := fun i => match i with | true => A | false => B
  let ι : ∀ i, C(↑(A ∩ B), U i) := fun i => match i with
    | true => ContinuousMap.inclusion inter_subset_left
    | false => ContinuousMap.inclusion inter_subset_right
  let φ := fun i => FundamentalGroup.map (ι i) x₀
  have hφ : ∀ i, Function.Injective (φ i) := fun i => match i with
    | true => hiA
    | false => hiB
  -- paths from the base point, in the overlap where possible
  let sp : ∀ x : ↑(A ∩ B), Path x₀ x := fun x => PathConnectedSpace.somePath x₀ x
  let τA : ∀ x : A, Path (ι true x₀) x := fun x =>
    if hx : (x : X) ∈ B then (sp ⟨x, x.2, hx⟩).map (ι true).continuous
    else PathConnectedSpace.somePath _ x
  let τB : ∀ x : B, Path (ι false x₀) x := fun x =>
    if hx : (x : X) ∈ A then (sp ⟨x, hx, x.2⟩).map (ι false).continuous
    else PathConnectedSpace.somePath _ x
  obtain ⟨ΦA, hΦA, hA'⟩ := exists_pathValue_of_hom
    (Monoid.PushoutI.of (φ := φ) true) τA (fun _ => 1)
  obtain ⟨ΦB, hΦB, hB'⟩ := exists_pathValue_of_hom
    (Monoid.PushoutI.of (φ := φ) false) τB (fun _ => 1)
  simp only [inv_one, mul_one, one_mul] at hA' hB'
  have hagree : ∀ (a b : A) (a' b' : B) (p : Path a b) (q : Path a' b'),
      (∀ t, (p t : X) = q t) → ΦA a b (mk p) = ΦB a' b' (mk q) := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨a', ha'⟩ ⟨b', hb'⟩ p q hpq
    obtain rfl : a = a' := by simpa using hpq 0
    obtain rfl : b = b' := by simpa using hpq 1
    let r : Path (⟨a, ha, ha'⟩ : ↑(A ∩ B)) ⟨b, hb, hb'⟩ :=
      { toFun := fun t => ⟨p t, (p t).2, hpq t ▸ (q t).2⟩
        continuous_toFun := (continuous_subtype_val.comp p.continuous).subtype_mk _
        source' := Subtype.ext (by simp)
        target' := Subtype.ext (by simp) }
    let g : FundamentalGroup ↑(A ∩ B) x₀ :=
      FundamentalGroup.fromPath (((mk (sp _)).trans (mk r)).trans (mk (sp _)).symm)
    have hp : p = r.map (ι true).continuous := Path.ext (funext fun t => rfl)
    have hq : q = r.map (ι false).continuous :=
      Path.ext (funext fun t => Subtype.ext (hpq t).symm)
    rw [hA', hB', show τA ⟨a, ha⟩ = (sp ⟨a, ha, ha'⟩).map (ι true).continuous from dif_pos ha',
      show τA ⟨b, hb⟩ = (sp ⟨b, hb, hb'⟩).map (ι true).continuous from dif_pos hb',
      show τB ⟨a, ha'⟩ = (sp ⟨a, ha, ha'⟩).map (ι false).continuous from dif_pos ha,
      show τB ⟨b, hb'⟩ = (sp ⟨b, hb, hb'⟩).map (ι false).continuous from dif_pos hb, hp, hq]
    have hg : ∀ i, φ i g = FundamentalGroup.fromPath
        (((mk ((sp _).map (ι i).continuous)).trans (mk (r.map (ι i).continuous))).trans
          (mk ((sp _).map (ι i).continuous)).symm) := fun i => by
      simp only [g, ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans]
      show mk (Path.map _ _) = _
      rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
    exact (congrArg _ (hg true)).symm.trans ((Monoid.PushoutI.of_apply_eq_base φ true g).trans
      ((Monoid.PushoutI.of_apply_eq_base φ false g).symm.trans (congrArg _ (hg false))))
  obtain ⟨Ψ, -, hΨA, -⟩ := exists_pathValue_of_two_open hA hB (fun x => hu.ge (mem_univ x))
    (hloc A hA) (hloc B hB) ΦA hΦA ΦB hΦB hagree
  have he : ΦA a b (mk γ) = ΦA a b (mk δ) := by
    rw [← hΨA, ← hΨA]
    exact congrArg _ (Path.Homotopic.Quotient.eq.2 h)
  rw [hA', hA'] at he
  have key := Monoid.PushoutI.of_injective hφ true he
  have := congrArg (fun z => ((mk (τA a)).symm.trans z).trans (mk (τA b))) key
  simpa [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc _ (mk (τA a)),
    Path.Homotopic.Quotient.eq] using this

variable {M M' C : Set X} (hM : IsClosed M) (hM' : IsClosed M') (hu : M ∪ M' = univ)
  (hC : M ∩ M' = C) {c : C × Ioo (-1 : ℝ) 1 → X} (hc : IsOpenEmbedding c)
  (hc0 : ∀ x : C, c (x, ⟨0, by simp⟩) = x)

omit [TopologicalSpace X] [LocallyPathConnectedSpace X] in
include hC hc0 in
private theorem subset_collar : M ∩ M' ⊆ range c :=
  fun z hz => ⟨_, hc0 ⟨z, hC.le hz⟩⟩

omit [LocallyPathConnectedSpace X] in
include hM' hu hC hc hc0 in
private theorem isOpen_union_collar : IsOpen (M ∪ range c) := by
  have : M ∪ range c = M'ᶜ ∪ range c := by
    refine subset_antisymm ?_ (union_subset_union_left _ fun z hz => ?_)
    · rintro z (hz | hz)
      · by_cases h : z ∈ M'
        · exact .inr (subset_collar hC hc0 ⟨hz, h⟩)
        · exact .inl h
      · exact .inr hz
    · exact (hu.ge (mem_univ z)).resolve_right hz
  rw [this]
  exact hM'.isOpen_compl.union hc.isOpen_range

omit [LocallyPathConnectedSpace X] in
include hM hM' hu hC hc hc0 in
/-- A closed piece is a retract of its union with the collar of the seam. -/
private theorem exists_retraction :
    ∃ r : C(↑(M ∪ range c), M), ∀ (z : X) (hz : z ∈ M), r ⟨z, .inl hz⟩ = ⟨z, hz⟩ := by
  classical
  have hCM : C ⊆ M := hC.ge.trans inter_subset_left
  let S : Set ↑(M ∪ range c) := Subtype.val ⁻¹' M'
  have hS : ∀ z : S, (z.1 : X) ∈ range c := fun z =>
    z.1.2.elim (fun h => subset_collar hC hc0 ⟨h, z.2⟩) id
  let proj : S → X := fun z => ((hc.isEmbedding.toHomeomorph.symm ⟨z.1, hS z⟩).1 : X)
  have hproj : Continuous proj := by fun_prop
  have hfix : ∀ z : S, (z.1 : X) ∈ M → proj z = z.1 := fun z hz => by
    have hzC : (z.1 : X) ∈ C := hC.le ⟨hz, z.2⟩
    have : hc.isEmbedding.toHomeomorph.symm ⟨z.1, hS z⟩ = (⟨z.1, hzC⟩, ⟨0, by simp⟩) :=
      hc.injective ((congrArg Subtype.val (hc.isEmbedding.toHomeomorph.apply_symm_apply _)).trans
        (hc0 ⟨_, hzC⟩).symm)
    show ((hc.isEmbedding.toHomeomorph.symm ⟨z.1, hS z⟩).1 : X) = _
    rw [this]
  let f : ↑(M ∪ range c) → X := fun z => if h : z ∈ S then proj ⟨z, h⟩ else z
  have hfS : ∀ z (h : z ∈ S), f z = proj ⟨z, h⟩ := fun z h => dif_pos h
  have hfM : ∀ z : ↑(M ∪ range c), (z : X) ∈ M → f z = z := fun z hz => by
    by_cases h : z ∈ S
    · rw [hfS z h, hfix ⟨z, h⟩ hz]
    · exact dif_neg h
  have hf : Continuous f := by
    rw [← continuousOn_univ, ← preimage_univ (f := (Subtype.val : ↑(M ∪ range c) → X)), ← hu,
      preimage_union]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hM.preimage continuous_subtype_val)
      (hM'.preimage continuous_subtype_val)
    · exact continuous_subtype_val.continuousOn.congr hfM
    · rw [continuousOn_iff_continuous_domRestrict]
      exact hproj.congr fun z => (hfS z z.2).symm
  have hmem : ∀ z, f z ∈ M := fun z => by
    by_cases h : z ∈ S
    · rw [hfS z h]
      exact hCM (hc.isEmbedding.toHomeomorph.symm ⟨z, hS ⟨z, h⟩⟩).1.2
    · rw [show f z = z from dif_neg h]
      exact (hu.ge (mem_univ (z : X))).resolve_right h
  exact ⟨⟨fun z => ⟨f z, hmem z⟩, hf.subtype_mk _⟩, fun z hz => Subtype.ext (hfM _ hz)⟩

omit [LocallyPathConnectedSpace X] in
include hM hM' hu hC hc hc0 in
/-- The collar injects into the union of the piece and itself when the seam injects into the
piece. -/
private theorem injective_collar (x : C)
    (hi : Function.Injective
      (FundamentalGroup.map (ContinuousMap.inclusion (hC.ge.trans inter_subset_left : C ⊆ M)) x))
    {N : Set X} (hN : N = range c) (hNM : N ⊆ M ∪ range c) (y : N) (hy : (y : X) = x) :
    Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hNM) y) := by
  subst hN
  have := (convex_Ioo (-1 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  obtain ⟨r, hr⟩ := exists_retraction hM hM' hu hC hc hc0
  let e := hc.isEmbedding.toHomeomorph
  let j : C(C, range c) := ⟨fun z => e (z, ⟨0, by simp⟩), by fun_prop⟩
  obtain rfl : y = j x := Subtype.ext (hy.trans (hc0 x).symm)
  refine (injective_iff_map_eq_one _).2 fun ℓ hℓ => ?_
  induction ℓ using Path.Homotopic.Quotient.ind with | mk ℓ => ?_
  obtain ⟨F⟩ : (ℓ.map (ContinuousMap.inclusion hNM).continuous).Homotopic (Path.refl _) :=
    Path.Homotopic.Quotient.eq.1 hℓ
  -- the loop pushed to the seam
  let L := (ℓ.map e.symm.continuous).cast (e.symm_apply_apply (x, _)).symm
    (e.symm_apply_apply (x, _)).symm
  let L₀ := (L.map continuous_fst).prod (Path.refl (⟨0, by simp⟩ : Ioo (-1 : ℝ) 1))
  obtain ⟨G⟩ : L.Homotopic L₀ := Path.Homotopic.Quotient.eq.1 (Collar.prodClass_ext (by
    rw [Path.Homotopic.projLeft, Path.Homotopic.projLeft, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_map]
    exact congrArg _ (Path.ext (funext fun t => rfl))))
  have hℓ₀ : ℓ.Homotopic (L₀.map e.continuous) := by
    refine (congrArg (Path.Homotopic · _) ?_).mpr
      (Path.Homotopic.map ⟨G⟩ (⟨e, e.continuous⟩ : C(_, range c)))
    exact Path.ext (funext fun t => (e.apply_symm_apply _).symm)
  have h₀ : (L.map continuous_fst).Homotopic (Path.refl x) := by
    have h1 : ((L₀.map e.continuous).map (ContinuousMap.inclusion hNM).continuous).Homotopic
        (Path.refl _) := ((hℓ₀.map (ContinuousMap.inclusion hNM)).symm).trans ⟨F⟩
    have hx : r (ContinuousMap.inclusion hNM (j x)) =
        ContinuousMap.inclusion (hC.ge.trans inter_subset_left : C ⊆ M) x := by
      have hxM : (x : X) ∈ M := (hC.ge.trans inter_subset_left : C ⊆ M) x.2
      rw [show ContinuousMap.inclusion hNM (j x) = ⟨x, .inl hxM⟩ from Subtype.ext (hc0 x), hr]
      rfl
    have h2 := ((h1.map r).pathCast hx.symm hx.symm)
    refine Path.Homotopic.Quotient.eq.1 (hi (Path.Homotopic.Quotient.eq.2 ?_))
    convert h2 using 1
    · refine Path.ext (funext fun t => ?_)
      have hzM : ((L t).1 : X) ∈ M := (hC.ge.trans inter_subset_left : C ⊆ M) (L t).1.2
      refine Eq.trans ?_ (congrArg r (Subtype.ext (hc0 (L t).1).symm :
        (⟨((L t).1 : X), .inl hzM⟩ : ↑(M ∪ range c)) = _))
      rw [hr]
      rfl
    · exact Path.ext (funext fun t => hx.symm)
  refine Path.Homotopic.Quotient.eq.2 (hℓ₀.trans ?_)
  obtain ⟨K⟩ := h₀.map j
  exact ⟨K⟩

include hloc hM hM' hu hC hc hc0 in
/-- If the seam of two closed path connected pieces injects into both on fundamental groups, then
paths in a piece that are homotopic in the whole space are homotopic in the piece. -/
theorem homotopic_of_homotopic_of_seam [PathConnectedSpace M] [PathConnectedSpace M']
    [PathConnectedSpace C]
    (hi : ∀ x : C, Function.Injective
      (FundamentalGroup.map (ContinuousMap.inclusion (hC.ge.trans inter_subset_left : C ⊆ M)) x))
    (hi' : ∀ x : C, Function.Injective
      (FundamentalGroup.map (ContinuousMap.inclusion (hC.ge.trans inter_subset_right : C ⊆ M')) x))
    {a b : M} (γ δ : Path a b)
    (h : (γ.map continuous_subtype_val).Homotopic (δ.map continuous_subtype_val)) :
    γ.Homotopic δ := by
  have hC' : M' ∩ M = C := inter_comm M M' ▸ hC
  have hu' : M' ∪ M = univ := union_comm M M' ▸ hu
  have := (convex_Ioo (-1 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have hN : (M ∪ range c) ∩ (M' ∪ range c) = range c := by
    rw [← inter_union_distrib_right]
    exact union_eq_right.2 (subset_collar hC hc0)
  have hNc : IsPathConnected (range c) := isPathConnected_range hc.continuous
  obtain ⟨x⟩ := (inferInstance : Nonempty C)
  have hpc : ∀ S : Set X, [PathConnectedSpace S] → C ⊆ S → IsPathConnected (S ∪ range c) :=
    fun S _ hS => (isPathConnected_iff_pathConnectedSpace.2 inferInstance).union hNc
      ⟨x, hS x.2, ⟨_, hc0 x⟩⟩
  have := isPathConnected_iff_pathConnectedSpace.1 (hpc M (hC.ge.trans inter_subset_left))
  have := isPathConnected_iff_pathConnectedSpace.1 (hpc M' (hC.ge.trans inter_subset_right))
  have := isPathConnected_iff_pathConnectedSpace.1 (hN.symm ▸ hNc)
  obtain ⟨r, hr⟩ := exists_retraction hM hM' hu hC hc hc0
  let i : C(M, ↑(M ∪ range c)) := ContinuousMap.inclusion subset_union_left
  have key := homotopic_of_homotopic_of_two_open hloc
    (isOpen_union_collar hM' hu hC hc hc0) (isOpen_union_collar hM hu' hC' hc hc0)
    (by rw [union_union_union_comm, hu, univ_union])
    ⟨x, hN.symm ▸ ⟨_, hc0 x⟩⟩ (injective_collar hM hM' hu hC hc hc0 x (hi x) hN _ _ rfl)
    (injective_collar hM' hM hu' hC' hc hc0 x (hi' x) hN _ _ rfl)
    (γ.map i.continuous) (δ.map i.continuous) h
  convert (key.map r).pathCast (hr a a.2).symm (hr b b.2).symm using 1 <;>
    exact Path.ext (funext fun t => (hr _ (Subtype.coe_prop _)).symm)

include hloc hM hM' hu hC hc hc0 in
/-- In the setting of `homotopic_of_homotopic_of_seam` the seam injects into the whole space. -/
theorem homotopic_of_homotopic_seam [PathConnectedSpace M] [PathConnectedSpace M']
    [PathConnectedSpace C]
    (hi : ∀ x : C, Function.Injective
      (FundamentalGroup.map (ContinuousMap.inclusion (hC.ge.trans inter_subset_left : C ⊆ M)) x))
    (hi' : ∀ x : C, Function.Injective
      (FundamentalGroup.map (ContinuousMap.inclusion (hC.ge.trans inter_subset_right : C ⊆ M')) x))
    {a b : C} (γ δ : Path a b)
    (h : (γ.map continuous_subtype_val).Homotopic (δ.map continuous_subtype_val)) :
    γ.Homotopic δ := by
  have hCM : C ⊆ M := hC.ge.trans inter_subset_left
  let i : C(C, M) := ContinuousMap.inclusion hCM
  have hM₁ := homotopic_of_homotopic_of_seam hloc hM hM' hu hC hc hc0 hi hi'
    (γ.map i.continuous) (δ.map i.continuous) h
  have h1 : mk ((γ.trans δ.symm).map i.continuous) = mk (Path.refl (i a)) := by
    rw [Path.map_trans, ← Path.map_symm, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.eq.2 hM₁, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.mk_refl]
  have h2 : mk (γ.trans δ.symm) = mk (Path.refl a) := hi a h1
  rw [← Path.Homotopic.Quotient.eq]
  calc mk γ = ((mk γ).trans (mk δ).symm).trans (mk δ) := by
        simp [Path.Homotopic.Quotient.trans_assoc]
    _ = mk δ := by
        rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans, h2,
          Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans]

end Canon

end
