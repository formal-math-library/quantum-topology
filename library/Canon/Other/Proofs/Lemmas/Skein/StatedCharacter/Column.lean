import Canon.Other.Proofs.Lemmas.Skein.HalfPlanePoint
import Canon.Other.Proofs.Lemmas.Skein.StatedCharacter.Criterion
import Canon.Other.Proofs.Lemmas.Skein.StatedCharacter.Models

/-!
# The stated relations modulo two

Let a stated tangle have the value one if it has no loops and opposite signs at the ends of each
arc, and zero otherwise. For every stated relation at the parameter one the values sum to zero
modulo two: the tangles agree outside a column, and inside it they are explicit curves.
-/

noncomputable section

open Set Function Module
open scoped Manifold ContDiff

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

namespace StatedTangle

open scoped Classical in
/-- One if there are no loops and the signs at the ends of each arc differ, else zero. -/
def signValue (α : StatedTangle F) : ZMod 2 := if α.HasOppositeSigns then 1 else 0

lemma signValue_of_iff {α : StatedTangle F} {n : ℕ} {K P : Set (F × ℝ)}
    {f : (F × ℝ → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)}
    (h : α.HasOppositeSigns ↔ StatedCharacter.IsDetermined K P f) :
    α.signValue = StatedCharacter.weight K P f := by
  classical
  exact if_congr h rfl rfl

lemma isBoundaryPoint_of_mem_plusPoints {α : StatedTangle F} {x : F × ℝ}
    (hx : x ∈ α.plusPoints) : (𝓡∂ 2).IsBoundaryPoint x.1 := by
  obtain ⟨p, hp⟩ := hx
  obtain ⟨rfl, -⟩ := Prod.mk_inj.1 hp
  exact α.isTangleBand.end_boundary p.1 p.2

end StatedTangle

namespace StatedCharacter

/-- A column whose chart is good: continuous, injective on `H` and open on the box. -/
structure IsGoodColumn (π : EuclideanSpace ℝ (Fin 3) → F) (box H : Set (EuclideanSpace ℝ (Fin 3)))
    (c r : ℝ) : Prop where
  continuous : Continuous (column π c r)
  injOn : InjOn (column π c r) H
  box_subset : box ⊆ H
  isOpen : IsOpen (column π c r '' box)

lemma space_ext {p q : EuclideanSpace ℝ (Fin 3)} (h0 : p 0 = q 0) (h1 : p 1 = q 1)
    (h2 : p 2 = q 2) : p = q := by
  ext i
  fin_cases i <;> assumption

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
lemma isGoodColumn_plane {ψ : EuclideanSpace ℝ (Fin 2) → F} (hψ : Topology.IsOpenEmbedding ψ)
    {c r : ℝ} (hr : 0 < r) : IsGoodColumn (ψ ∘ planePoint) modelBox univ c r where
  continuous := by
    refine (hψ.continuous.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))).prodMk
      (by fun_prop)
    fin_cases i <;> simp <;> fun_prop
  injOn := by
    intro p _ q _ e
    have e' : planePoint p = planePoint q := hψ.injective (congrArg Prod.fst e)
    have e2 : c + r * p 2 = c + r * q 2 := congrArg Prod.snd e
    exact space_ext (congrArg (· 0) e' :) (congrArg (· 1) e' :)
      (mul_left_cancel₀ hr.ne' (by linarith))
  box_subset := subset_univ _
  isOpen := by
    have e : column (ψ ∘ planePoint) c r '' modelBox =
        (ψ '' {q | |q 0| < 1 ∧ |q 1| < 1}) ×ˢ Ioo (c - r) (c + r) := by
      ext ⟨x, z⟩
      constructor
      · rintro ⟨p, hp, h⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 h
        obtain ⟨h₁, h₂⟩ := abs_lt.1 (hp 2)
        exact ⟨⟨planePoint p, ⟨hp 0, hp 1⟩, rfl⟩, by nlinarith, by nlinarith⟩
      · rintro ⟨⟨q, hq, rfl⟩, hz⟩
        refine ⟨modelPoint (q 0) (q 1) ((z - c) / r), modelPoint_mem_modelBox.2 ⟨hq.1, hq.2, ?_⟩,
          Prod.ext (congrArg ψ ?_) ?_⟩
        · rw [abs_lt, lt_div_iff₀ hr, div_lt_iff₀ hr]
          constructor <;> linarith [hz.1, hz.2]
        · ext i; fin_cases i <;> rfl
        · show c + r * ((z - c) / r) = z
          field_simp
          ring
    rw [e]
    exact (hψ.isOpenMap _ ((isOpen_lt (continuous_abs.comp (PiLp.continuous_apply 2 _ 0))
      continuous_const).inter (isOpen_lt (continuous_abs.comp (PiLp.continuous_apply 2 _ 1))
      continuous_const))).prod isOpen_Ioo

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
lemma isGoodColumn_halfPlane {ψ : EuclideanHalfSpace 2 → F} (hψ : Topology.IsOpenEmbedding ψ)
    {c r : ℝ} (hr : 0 < r) :
    IsGoodColumn (ψ ∘ halfPlanePoint) halfBox {p | 0 ≤ p 0} c r where
  continuous := by
    refine (hψ.continuous.comp (((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => ?_)).subtype_mk _)).prodMk (by fun_prop)
    fin_cases i <;> simp <;> fun_prop
  injOn := by
    intro p hp q hq e
    obtain ⟨h0, h1⟩ := halfPlanePoint_inj hp hq (hψ.injective (congrArg Prod.fst e))
    have e2 : c + r * p 2 = c + r * q 2 := congrArg Prod.snd e
    exact space_ext h0 h1 (mul_left_cancel₀ hr.ne' (by linarith))
  box_subset := fun p hp => hp.1
  isOpen := by
    have e : column (ψ ∘ halfPlanePoint) c r '' halfBox =
        (ψ '' {q | |q.1 0| < 1 ∧ |q.1 1| < 1}) ×ˢ Ioo (c - r) (c + r) := by
      ext ⟨x, z⟩
      constructor
      · rintro ⟨p, hp, h⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 h
        obtain ⟨h₁, h₂⟩ := abs_lt.1 (hp.2 2)
        refine ⟨⟨halfPlanePoint p, ?_, rfl⟩, by nlinarith, by nlinarith⟩
        simp only [mem_ofPred_eq, val_halfPlanePoint hp.1]
        exact ⟨by simpa using hp.2 0, by simpa using hp.2 1⟩
      · rintro ⟨⟨q, hq, rfl⟩, hz⟩
        refine ⟨modelPoint (q.1 0) (q.1 1) ((z - c) / r), ⟨q.2, modelPoint_mem_modelBox.2
          ⟨hq.1, hq.2, ?_⟩⟩, Prod.ext (congrArg ψ (Subtype.ext ?_)) ?_⟩
        · rw [abs_lt, lt_div_iff₀ hr, div_lt_iff₀ hr]
          constructor <;> linarith [hz.1, hz.2]
        · rw [val_halfPlanePoint (by simpa using q.2)]
          ext i; fin_cases i <;> rfl
        · show c + r * ((z - c) / r) = z
          field_simp
          ring
    rw [e]
    have hc : ∀ i, Continuous fun q : EuclideanHalfSpace 2 => |q.1 i| := fun i =>
      continuous_abs.comp ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val)
    exact (hψ.isOpenMap _ ((isOpen_lt (hc 0) continuous_const).inter
      (isOpen_lt (hc 1) continuous_const))).prod isOpen_Ioo

section Agree

variable {π : EuclideanSpace ℝ (Fin 3) → F} {box H : Set (EuclideanSpace ℝ (Fin 3))} {c r : ℝ}
  {K : Set (FramedPoint F)} {E : Set ((F × ℝ) × ℤˣ)} {S : Set (EuclideanSpace ℝ (Fin 3))}
  {e : Set (EuclideanSpace ℝ (Fin 3) × ℤˣ)} {α : StatedTangle F}

lemma image_eq_of_agrees (h : AgreesInColumn π box c r K E S e α) :
    α.image = Bundle.TotalSpace.proj '' K ∪ column π c r '' (S ∩ box) := by
  rw [Tangle.image, h.1, image_union, columnPiece, image_image]

lemma plusPoints_eq_of_agrees (h : AgreesInColumn π box c r K E S e α) :
    α.plusPoints = {x | (x, 1) ∈ E} ∪ column π c r '' {p | (p, 1) ∈ e} := by
  ext x
  simp only [StatedTangle.plusPoints, h.2, columnEnds, mem_ofPred_eq, mem_union, mem_image,
    Prod.exists, Prod.mk_inj]
  grind

lemma outside_eq (hk : IsColumn π box c r K) (h : AgreesInColumn π box c r K E S e α) :
    Bundle.TotalSpace.proj '' K = α.image \ column π c r '' box := by
  rw [image_eq_of_agrees h, union_sdiff_distrib, hk.2.2.2.sdiff_eq_left,
    sdiff_eq_empty.2 (image_mono inter_subset_right), union_empty]

variable [T2Space F]

lemma isClosed_outside (hg : IsGoodColumn π box H c r) (hk : IsColumn π box c r K)
    (h : AgreesInColumn π box c r K E S e α) : IsClosed (Bundle.TotalSpace.proj '' K) :=
  outside_eq hk h ▸ α.isCompact_image.isClosed.sdiff hg.isOpen

/-- An end of a model curve outside the box lies in the fixed part. -/
lemma mem_outside (hg : IsGoodColumn π box H c r) (hk : IsColumn π box c r K)
    (h : AgreesInColumn π box c r K E S e α) {γ : C(ℝ, EuclideanSpace ℝ (Fin 3))}
    (hγ : γ '' Ioo 0 1 ⊆ S ∩ box) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (htH : γ t ∈ H)
    (htb : γ t ∉ box) : column π c r (γ t) ∈ Bundle.TotalSpace.proj '' K := by
  rw [outside_eq hk h]
  refine ⟨?_, fun ⟨q, hq, e⟩ => htb (hg.injOn (hg.box_subset hq) htH e ▸ hq)⟩
  have hsub : (column π c r ∘ γ) '' Ioo 0 1 ⊆ α.image := by
    rw [image_comp, image_eq_of_agrees h]
    exact (image_mono hγ).trans subset_union_right
  refine α.isCompact_image.isClosed.closure_subset_iff.2 hsub ?_
  refine image_closure_subset_closure_image (hg.continuous.comp γ.continuous) ?_
  rw [closure_Ioo zero_ne_one]
  exact mem_image_of_mem _ ht

/-- The value of a tangle whose part in the column consists of strands, read off the rest. -/
lemma signValue_eq_weight {n : ℕ} (hg : IsGoodColumn π box H c r)
    (γ : Fin n → C(ℝ, EuclideanSpace ℝ (Fin 3))) {L : Set (F × ℝ)} (hL : IsClosed L)
    (hH : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, γ j t ∈ H) (hinj : ∀ j, InjOn (γ j) (Icc 0 1))
    (h0 : ∀ j, column π c r (γ j 0) ∈ L) (h1 : ∀ j, column π c r (γ j 1) ∈ L)
    (hout : ∀ j, Disjoint L (column π c r '' (γ j '' Ioo 0 1)))
    (hpair : Pairwise (Disjoint on fun j => γ j '' Ioo 0 1))
    (hX : α.image = L ∪ ⋃ j, column π c r '' (γ j '' Ioo 0 1)) (hP : α.plusPoints ⊆ L) :
    α.signValue = weight L α.plusPoints
      (jumps (fun j => column π c r (γ j 0)) fun j => column π c r (γ j 1)) := by
  refine StatedTangle.signValue_of_iff ?_
  rw [α.hasOppositeSigns_iff_determines]
  have hX' : α.image = L ∪ ⋃ j, (column π c r ∘ γ j) '' Ioo 0 1 := by
    simp only [hX, image_comp]
  have hγinj : ∀ j, InjOn (column π c r ∘ γ j) (Icc 0 1) := fun j =>
    hg.injOn.comp (hinj j) (hH j)
  refine determines_union_segments hL (fun j => column π c r ∘ γ j)
    (fun j => (hg.continuous.comp (γ j).continuous).continuousOn) h0 h1
    (fun j => by rw [image_comp]; exact hout j) ?_ hX' hP fun hd j => ?_
  · intro i j hij
    simp only [onFun, image_comp]
    exact Set.disjoint_image_image fun p ⟨s, hs, es⟩ q ⟨t, ht, et⟩ e =>
      Set.disjoint_left.1 (hpair hij) ⟨s, hs, es⟩ (by
        rw [hg.injOn (es ▸ hH i s (Ioo_subset_Icc_self hs))
            (et ▸ hH j t (Ioo_subset_Icc_self ht)) e]
        exact ⟨t, ht, et⟩)
  refine StatedTangle.exists_separation ((α.hasOppositeSigns_iff_determines).2 hd).1
    (hg.continuous.comp (γ j).continuous).continuousOn (hγinj j) fun t ht => ?_
  rw [hX']
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · exact .inl (h0 j)
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · exact .inl (h1 j)
  exact .inr (mem_iUnion.2 ⟨j, mem_image_of_mem _ ⟨ht0, ht1⟩⟩)

/-- Two strands joining far ends. -/
lemma signValue_eq_weight_two (hg : IsGoodColumn π box H c r) (hk : IsColumn π box c r K)
    (h : AgreesInColumn π box c r K E S ∅ α) {γ₀ γ₁ : C(ℝ, EuclideanSpace ℝ (Fin 3))}
    (hS : S ∩ box = γ₀ '' Ioo 0 1 ∪ γ₁ '' Ioo 0 1) (hH₀ : ∀ t ∈ Icc (0 : ℝ) 1, γ₀ t ∈ H)
    (hH₁ : ∀ t ∈ Icc (0 : ℝ) 1, γ₁ t ∈ H) (hi₀ : InjOn γ₀ (Icc 0 1)) (hi₁ : InjOn γ₁ (Icc 0 1))
    (hne : ∀ u v, γ₀ u ≠ γ₁ v) {a b a' b' : EuclideanSpace ℝ (Fin 3)} (ha : γ₀ 0 = a)
    (ha' : γ₀ 1 = a') (hb : γ₁ 0 = b) (hb' : γ₁ 1 = b') (hends : a ∉ box ∧ a' ∉ box ∧ b ∉ box ∧
      b' ∉ box) (hP : {x | (x, (1 : ℤˣ)) ∈ E} ⊆ Bundle.TotalSpace.proj '' K) :
    α.signValue = weight (Bundle.TotalSpace.proj '' K) {x | (x, 1) ∈ E}
      (jumps ![column π c r a, column π c r b] ![column π c r a', column π c r b']) := by
  have hPe : α.plusPoints = {x | (x, 1) ∈ E} := by simp [plusPoints_eq_of_agrees h]
  have z : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have o : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have sub₀ : γ₀ '' Ioo 0 1 ⊆ S ∩ box := hS ▸ subset_union_left
  have sub₁ : γ₁ '' Ioo 0 1 ⊆ S ∩ box := hS ▸ subset_union_right
  have key := signValue_eq_weight (α := α) hg ![γ₀, γ₁] (isClosed_outside hg hk h)
    (Fin.forall_fin_two.2 ⟨hH₀, hH₁⟩) (Fin.forall_fin_two.2 ⟨hi₀, hi₁⟩)
    (Fin.forall_fin_two.2 ⟨mem_outside hg hk h sub₀ z (hH₀ _ z) (ha.symm ▸ hends.1),
      mem_outside hg hk h sub₁ z (hH₁ _ z) (hb.symm ▸ hends.2.2.1)⟩)
    (Fin.forall_fin_two.2 ⟨mem_outside hg hk h sub₀ o (hH₀ _ o) (ha'.symm ▸ hends.2.1),
      mem_outside hg hk h sub₁ o (hH₁ _ o) (hb'.symm ▸ hends.2.2.2)⟩)
    (Fin.forall_fin_two.2 ⟨hk.2.2.2.mono_right (image_mono (sub₀.trans inter_subset_right)),
      hk.2.2.2.mono_right (image_mono (sub₁.trans inter_subset_right))⟩)
    ?_ ?_ (hPe ▸ hP)
  · rw [key, hPe, show (fun j => column π c r (![γ₀, γ₁] j 0)) =
        ![column π c r a, column π c r b] from funext (Fin.forall_fin_two.2
          ⟨by simp [ha], by simp [hb]⟩),
      show (fun j => column π c r (![γ₀, γ₁] j 1)) = ![column π c r a', column π c r b'] from
        funext (Fin.forall_fin_two.2 ⟨by simp [ha'], by simp [hb']⟩)]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact Set.disjoint_left.2 fun _ ⟨u, _, hu⟩ ⟨v, _, hv⟩ => hne u v (hu.trans hv.symm)
      | exact Set.disjoint_left.2 fun _ ⟨u, _, hu⟩ ⟨v, _, hv⟩ => hne v u (hv.trans hu.symm)
  · rw [image_eq_of_agrees h, hS, image_union]
    congr 1
    ext x
    simp [mem_iUnion, Fin.exists_fin_two]

end Agree

section Interior

/-- A linear map of the plane which carries the standard frame to a positive frame is bijective. -/
lemma bijective_of_isPositiveFrame {o : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))}
    {D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hf : IsPositiveFrame o fun i =>
      D (EuclideanSpace.single (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ)) i) (1 : ℝ))) :
    Bijective D := by
  obtain ⟨f, -, -, hfv⟩ := hf
  have hli : LinearIndependent ℝ fun i =>
      D (EuclideanSpace.single (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ)) i) (1 : ℝ)) := by
    by_contra hdep
    exact hfv.ne' (f.map_linearDependent _ hdep)
  have hsurj : Surjective D.toLinearMap := by
    rw [← LinearMap.range_eq_top, eq_top_iff,
      ← hli.span_eq_top_of_card_eq_finrank' (Fintype.card_fin _), Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨_, rfl⟩
  exact ⟨LinearMap.injective_iff_surjective.2 hsurj, hsurj⟩

variable {o : ManifoldOrientation (𝓡∂ 2) F} {N : Type*} [TopologicalSpace N]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) G}
  [ChartedSpace G N]

/-- A map whose differential carries a frame to a positive frame preserves interior points. -/
lemma isInteriorPoint_of_isPositiveFrame {ψ : N → F} {p : N}
    (hψ : MDifferentiableAt J (𝓡∂ 2) ψ p)
    (hf : IsPositiveFrame (o.orient (ψ p)) fun i => differential J (𝓡∂ 2) ψ p
      (EuclideanSpace.single (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ)) i) (1 : ℝ)))
    (hp : J.IsInteriorPoint p) : (𝓡∂ 2).IsInteriorPoint (ψ p) :=
  hψ.isInteriorPoint_of_surjective_mfderiv (bijective_of_isPositiveFrame hf).surjective hp

end Interior

variable [T2Space F] {o : ManifoldOrientation (𝓡∂ 2) F} {α α' αA αB β : StatedTangle F}

/-- At a Kauffman triple the values sum to zero. -/
theorem signValue_kauffman (h : IsStatedKauffmanTriple o α αA αB) :
    α.signValue = αA.signValue + αB.signValue := by
  obtain ⟨ψ, c, r, K, E, hψ, hk, hX, hA, hB⟩ := h
  have hg := isGoodColumn_plane (c := c) hψ.1 hk.1
  have hP : {x | (x, (1 : ℤˣ)) ∈ E} ⊆ Bundle.TotalSpace.proj '' K := by
    intro x hx
    have hx' : x ∈ α.plusPoints := by rw [plusPoints_eq_of_agrees hX]; exact .inl hx
    have := α.plusPoints_subset_image hx'
    rw [image_eq_of_agrees hX] at this
    refine this.resolve_right fun ⟨p, _, hp⟩ => ?_
    refine ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x.1).1 ?_
      (StatedTangle.isBoundaryPoint_of_mem_plusPoints hx')
    rw [← hp]
    show (𝓡∂ 2).IsInteriorPoint (ψ (planePoint p))
    exact isInteriorPoint_of_isPositiveFrame (hψ.2.1.mdifferentiableAt (by simp)) (hψ.2.2 _)
      BoundarylessManifold.isInteriorPoint
  obtain ⟨na, na', nb, nb'⟩ := crossingEnds_notMem_modelBox
  obtain ⟨e₀, e₁, e₂, e₃⟩ := smoothingArc_ends
  have hu : ∀ γ : C(ℝ, EuclideanSpace ℝ (Fin 3)), ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ univ :=
    fun _ _ _ => trivial
  have vX := signValue_eq_weight_two hg hk hX crossingModel_inter_modelBox (hu _) (hu _)
    injective_overArc.injOn injective_underArc.injOn overArc_ne_underArc overArc_ends.1
    overArc_ends.2 underArc_ends.1 underArc_ends.2 ⟨na, na', nb, nb'⟩ hP
  have vA := signValue_eq_weight_two hg hk hA smoothingModelA_inter_modelBox (hu _) (hu _)
    (injective_smoothingArc _).injOn (injective_smoothingArc _).injOn smoothingArc_ne e₀ e₁ e₂ e₃
    ⟨na, nb', nb, na'⟩ hP
  have vB := signValue_eq_weight_two hg hk hB smoothingModelB_inter_modelBox (hu _) (hu _)
    (injective_flipSecond.comp (injective_smoothingArc _)).injOn
    (injective_flipSecond.comp (injective_smoothingArc _)).injOn
    (fun u v e => smoothingArc_ne u v (injective_flipSecond e))
    (a := modelPoint (-1) 0 0) (a' := modelPoint 0 (-1) 0) (b := modelPoint 0 1 0)
    (b' := modelPoint 1 0 0) (by simp [e₀, flipSecond_modelPoint])
    (by simp [e₁, flipSecond_modelPoint]) (by simp [e₂, flipSecond_modelPoint])
    (by simp [e₃, flipSecond_modelPoint]) ⟨na, nb, nb', na'⟩ hP
  have m : ∀ {S : Set _} (h' : AgreesInColumn (ψ ∘ planePoint) modelBox c r K E S ∅ α)
      (γ : C(ℝ, EuclideanSpace ℝ (Fin 3))), γ '' Ioo 0 1 ⊆ S ∩ modelBox → ∀ t ∈ Icc (0 : ℝ) 1,
      γ t ∉ modelBox → column (ψ ∘ planePoint) c r (γ t) ∈ Bundle.TotalSpace.proj '' K :=
    fun h' γ hs t ht hb => mem_outside hg hk h' hs ht trivial hb
  have hs₀ : overArc '' Ioo 0 1 ⊆ crossingModel ∩ modelBox :=
    crossingModel_inter_modelBox ▸ subset_union_left
  have hs₁ : underArc '' Ioo 0 1 ⊆ crossingModel ∩ modelBox :=
    crossingModel_inter_modelBox ▸ subset_union_right
  rw [vX, vA, vB]
  refine (weight_pairings (K := Bundle.TotalSpace.proj '' K) ?_ ?_ ?_ ?_).trans (add_comm _ _)
  · simpa [overArc_ends.1] using
      m hX overArc hs₀ 0 (left_mem_Icc.2 zero_le_one) (overArc_ends.1.symm ▸ na)
  · simpa [underArc_ends.1] using
      m hX underArc hs₁ 0 (left_mem_Icc.2 zero_le_one) (underArc_ends.1.symm ▸ nb)
  · simpa [overArc_ends.2] using
      m hX overArc hs₀ 1 (right_mem_Icc.2 zero_le_one) (overArc_ends.2.symm ▸ na')
  · simpa [underArc_ends.2] using
      m hX underArc hs₁ 1 (right_mem_Icc.2 zero_le_one) (underArc_ends.2.symm ▸ nb')

/-- A tangle with a trivial loop has the value zero. -/
theorem signValue_trivialLoop (h : IsStatedTrivialLoop o β α) : α.signValue = 0 := by
  classical
  obtain ⟨ψ, c, r, hψ, hk, hα⟩ := h
  have hg := isGoodColumn_plane (c := c) hψ.1 hk.1
  have hPe : α.plusPoints = β.plusPoints := by
    rw [plusPoints_eq_of_agrees hα]
    simp [StatedTangle.plusPoints]
  refine if_neg fun ho => ?_
  rw [α.hasOppositeSigns_iff_determines, image_eq_of_agrees hα, unknotModel_inter_modelBox,
    hPe] at ho
  refine not_determines_union β.isCompact_image.isClosed
    ((isCompact_Icc.image circleArc.continuous).image hg.continuous).isClosed ?_
    ⟨_, mem_image_of_mem _ (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one))⟩
    β.plusPoints_subset_image ho
  exact hk.2.2.2.mono_right (image_mono (unknotModel_inter_modelBox ▸ inter_subset_right))

/-- A small arc with opposite signs is invisible and one with equal signs gives zero. -/
theorem signValue_capExtension {ε ε' : ℤˣ} (h : IsCapExtension o ε ε' β α) :
    α.signValue = if ε = ε' then 0 else β.signValue := by
  classical
  obtain ⟨ψ, c, r, hψ, hk, -, hα⟩ := h
  have hg := isGoodColumn_halfPlane (c := c) hψ.1 hk.1
  set B := column (ψ ∘ halfPlanePoint) c r '' (capArc '' Icc 0 1) with hB
  have hBc : IsClosed B :=
    ((isCompact_Icc.image capArc.continuous).image hg.continuous).isClosed
  have hBp : IsPreconnected B :=
    (isPreconnected_Icc.image _ capArc.continuous.continuousOn).image _ hg.continuous.continuousOn
  have hbox : capArc '' Icc 0 1 ⊆ halfBox := capModel_inter_halfBox ▸ inter_subset_right
  have hd : Disjoint β.image B := hk.2.2.2.mono_right (image_mono hbox)
  have himg : α.image = β.image ∪ B := by
    rw [image_eq_of_agrees hα, capModel_inter_halfBox]
    rfl
  set x := column (ψ ∘ halfPlanePoint) c r capHighEnd
  set y := column (ψ ∘ halfPlanePoint) c r capLowEnd
  have hx : x ∈ B := mem_image_of_mem _ ⟨0, left_mem_Icc.2 zero_le_one, capArc_ends.1⟩
  have hy : y ∈ B := mem_image_of_mem _ ⟨1, right_mem_Icc.2 zero_le_one, capArc_ends.2⟩
  have hm : capHighEnd ∈ halfBox ∧ capLowEnd ∈ halfBox :=
    ⟨hbox ⟨0, left_mem_Icc.2 zero_le_one, capArc_ends.1⟩,
      hbox ⟨1, right_mem_Icc.2 zero_le_one, capArc_ends.2⟩⟩
  have hxy : x ≠ y := fun e => by
    have := congrArg (· 1) (hg.injOn (hg.box_subset hm.1) (hg.box_subset hm.2) e)
    norm_num [capHighEnd, capLowEnd] at this
  have hPe : α.plusPoints = β.plusPoints ∪ column (ψ ∘ halfPlanePoint) c r ''
      {p | (p, 1) ∈ ({(capHighEnd, ε), (capLowEnd, ε')} :
        Set (EuclideanSpace ℝ (Fin 3) × ℤˣ))} :=
    plusPoints_eq_of_agrees hα
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or ε' with rfl | rfl
  · refine (if_neg ?_).trans (if_pos rfl).symm
    rw [α.hasOppositeSigns_iff_determines, himg, hPe]
    refine not_determines_of_preconnected subset_union_right hBp hx hy hxy ?_ ?_ <;>
      exact .inr (mem_image_of_mem _ (by simp))
  · refine (if_congr ?_ rfl rfl).trans (if_neg (by decide)).symm
    rw [α.hasOppositeSigns_iff_determines, β.hasOppositeSigns_iff_determines, himg, hPe,
      show {p | (p, (1 : ℤˣ)) ∈ ({(capHighEnd, 1), (capLowEnd, -1)} :
        Set (EuclideanSpace ℝ (Fin 3) × ℤˣ))} = {capHighEnd} by ext; simp, image_singleton,
      union_singleton]
    exact determines_union_insert β.isCompact_image.isClosed hBc hd hBp
      β.plusPoints_subset_image hx
  · refine (if_congr ?_ rfl rfl).trans (if_neg (by decide)).symm
    rw [α.hasOppositeSigns_iff_determines, β.hasOppositeSigns_iff_determines, himg, hPe,
      show {p | (p, (1 : ℤˣ)) ∈ ({(capHighEnd, -1), (capLowEnd, 1)} :
        Set (EuclideanSpace ℝ (Fin 3) × ℤˣ))} = {capLowEnd} by ext; simp, image_singleton,
      union_singleton]
    exact determines_union_insert β.isCompact_image.isClosed hBc hd hBp
      β.plusPoints_subset_image hy
  · refine (if_neg ?_).trans (if_pos rfl).symm
    rw [α.hasOppositeSigns_iff_determines, himg, hPe,
      show {p | (p, (1 : ℤˣ)) ∈ ({(capHighEnd, -1), (capLowEnd, -1)} :
        Set (EuclideanSpace ℝ (Fin 3) × ℤˣ))} = ∅ by ext; simp, image_empty, union_empty]
    exact not_determines_union β.isCompact_image.isClosed hBc hd ⟨x, hx⟩ β.plusPoints_subset_image

/-- Two strands meeting the edge, the one marked at the edge in the place `σ`: the value is
that of the rest with the far end of the marked strand. -/
lemma signValue_strands {ψ : EuclideanHalfSpace 2 → F} {c r : ℝ} {K : Set (FramedPoint F)}
    {E : Set ((F × ℝ) × ℤˣ)} {δ : StatedTangle F} {e : Set (EuclideanSpace ℝ (Fin 3) × ℤˣ)}
    {σ : ℝ} (hg : IsGoodColumn (ψ ∘ halfPlanePoint) halfBox {p | 0 ≤ p 0} c r)
    (hk : IsColumn (ψ ∘ halfPlanePoint) halfBox c r K) (hσ : σ = 1 ∨ σ = -1)
    (hδ : AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r K E strandsModel e δ)
    (he : {p | (p, (1 : ℤˣ)) ∈ e} = {strandArc σ 0})
    (hP : {x | (x, (1 : ℤˣ)) ∈ E} ⊆ Bundle.TotalSpace.proj '' K)
    (haL : column (ψ ∘ halfPlanePoint) c r (strandArc (-1) 1) ∈ Bundle.TotalSpace.proj '' K)
    (hbL : column (ψ ∘ halfPlanePoint) c r (strandArc 1 1) ∈ Bundle.TotalSpace.proj '' K) :
    δ.signValue = weight (Bundle.TotalSpace.proj '' K) {x | (x, 1) ∈ E}
      (LinearMap.pi fun _ : Fin 1 =>
        LinearMap.proj (column (ψ ∘ halfPlanePoint) c r (strandArc σ 1))) := by
  classical
  set Φ := column (ψ ∘ halfPlanePoint) c r
  set L := Bundle.TotalSpace.proj '' K
  set P := {x | (x, (1 : ℤˣ)) ∈ E}
  have z : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hH : ∀ σ : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, strandArc σ t ∈ {p | 0 ≤ p 0} := fun σ t ht => ht.1
  have hLc : IsClosed L := isClosed_outside hg hk hδ
  have hS : strandsModel ∩ halfBox = strandArc (-σ) '' Ico 0 1 ∪ strandArc σ '' Ico 0 1 := by
    rcases hσ with rfl | rfl
    · exact strandsModel_inter_halfBox
    · rw [neg_neg, union_comm]; exact strandsModel_inter_halfBox
  have hmem : ∀ τ, τ = σ ∨ τ = -σ → ∀ t ∈ Ico (0 : ℝ) 1, strandArc τ t ∈ halfBox := by
    rintro τ (rfl | rfl) t ht
    · exact (hS.symm.subset (.inr (mem_image_of_mem _ ht))).2
    · exact (hS.symm.subset (.inl (mem_image_of_mem _ ht))).2
  set p := Φ (strandArc (-σ) 0)
  set q := Φ (strandArc σ 0)
  have hpL : p ∉ L := fun h => Set.disjoint_left.1 hk.2.2.2 h
    (mem_image_of_mem _ (hmem _ (.inr rfl) 0 ⟨le_rfl, one_pos⟩))
  have hqL : q ∉ L := fun h => Set.disjoint_left.1 hk.2.2.2 h
    (mem_image_of_mem _ (hmem _ (.inl rfl) 0 ⟨le_rfl, one_pos⟩))
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hne : ∀ u v, strandArc (-σ) u ≠ strandArc σ v := fun u v e => by
    have := congrArg (· 1) e
    simp [strandArc] at this
    exact hσ0 (by linarith)
  have hpq : p ≠ q := fun e => hne 0 0 (hg.injOn (hH _ 0 z) (hH _ 0 z) e)
  have hinj : ∀ τ, InjOn (strandArc τ) (Icc 0 1) := fun τ u _ v _ e => congrArg (· 0) e
  have hPδ : δ.plusPoints = insert q P := by
    rw [plusPoints_eq_of_agrees hδ, he, image_singleton, union_singleton]
  have hfar : Φ (strandArc (-σ) 1) ∈ L ∧ Φ (strandArc σ 1) ∈ L := by
    rcases hσ with rfl | rfl
    · exact ⟨haL, hbL⟩
    · rw [neg_neg]; exact ⟨hbL, haL⟩
  have key := signValue_eq_weight (α := δ) hg ![strandArc (-σ), strandArc σ]
    (L := L ∪ {p, q}) (hLc.union (Set.toFinite _).isClosed)
    (Fin.forall_fin_two.2 ⟨hH _, hH _⟩) (Fin.forall_fin_two.2 ⟨hinj _, hinj _⟩)
    (Fin.forall_fin_two.2 ⟨.inr (.inl rfl), .inr (.inr rfl)⟩)
    (Fin.forall_fin_two.2 ⟨.inl hfar.1, .inl hfar.2⟩) ?_ ?_ ?_ ?_
  · rw [key, hPδ]
    refine Eq.trans ?_ (if_congr (isDetermined_union_ends hLc hP hfar.1 hfar.2 hpL hqL hpq) rfl rfl)
    show weight _ _ _ = weight _ _ _
    congr 2 <;> funext j <;> fin_cases j <;> rfl
  · have hout : ∀ τ, τ = σ ∨ τ = -σ →
        Disjoint (L ∪ {p, q}) (Φ '' (strandArc τ '' Ioo 0 1)) := by
      intro τ hτ
      rw [Set.disjoint_left]
      rintro x hx ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      have hb := hmem τ hτ t (Ioo_subset_Ico_self ht)
      rcases hx with hx | hx
      · exact Set.disjoint_left.1 hk.2.2.2 hx (mem_image_of_mem _ hb)
      · rcases hx with hx | hx <;>
          exact ht.1.ne' (by
            simpa [strandArc] using congrArg (· 0) (hg.injOn hb.1 (hH _ 0 z) hx))
    exact Fin.forall_fin_two.2 ⟨hout _ (.inr rfl), hout _ (.inl rfl)⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact Set.disjoint_left.2 fun _ ⟨u, _, hu⟩ ⟨v, _, hv⟩ => hne u v (hu.trans hv.symm)
      | exact Set.disjoint_left.2 fun _ ⟨u, _, hu⟩ ⟨v, _, hv⟩ => hne v u (hv.trans hu.symm)
  · rw [image_eq_of_agrees hδ, hS, ← Ioo_union_left one_pos]
    simp only [image_union, image_singleton]
    have hU : (⋃ j, Φ '' (![strandArc (-σ), strandArc σ] j '' Ioo 0 1)) =
        Φ '' (strandArc (-σ) '' Ioo 0 1) ∪ Φ '' (strandArc σ '' Ioo 0 1) :=
      Set.ext fun _ => mem_iUnion.trans Fin.exists_fin_two
    rw [hU, insert_eq]
    simp only [p, q, L, Φ]
    ac_rfl
  · rw [hPδ]
    exact insert_subset (.inr (.inr rfl)) (hP.trans subset_union_left)

/-- At a boundary triple the values sum to zero. -/
theorem signValue_boundaryTriple (h : IsBoundaryTriple o α α' β) :
    α.signValue = α'.signValue + β.signValue := by
  classical
  obtain ⟨ψ, c, r, K, E, hψ, hk, -, hA, hA', hβ⟩ := h
  have hg := isGoodColumn_halfPlane (c := c) hψ.1 hk.1
  set Φ := column (ψ ∘ halfPlanePoint) c r
  set L := Bundle.TotalSpace.proj '' K
  set P := {x | (x, (1 : ℤˣ)) ∈ E}
  have z : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hsub : turnArc '' Ioo 0 1 ⊆ turnbackModel ∩ halfBox :=
    turnbackModel_inter_halfBox.symm.subset
  have hH : ∀ σ : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, strandArc σ t ∈ {p | 0 ≤ p 0} := fun σ t ht => ht.1
  have hHt : ∀ t ∈ Icc (0 : ℝ) 1, turnArc t ∈ {p | 0 ≤ p 0} := fun t ht => by
    show 0 ≤ 1 - Real.cos (halfAngle t) / 2
    linarith [Real.cos_le_one (halfAngle t)]
  have hnb : ∀ σ : ℝ, strandArc σ 1 ∉ halfBox := fun σ hm =>
    lt_irrefl (1 : ℝ) (by simpa [strandArc] using hm.2 0)
  have haL : Φ (strandArc (-1) 1) ∈ L := by
    rw [← turnArc_zero]
    exact mem_outside hg hk hβ hsub z (hHt _ z) (turnArc_zero ▸ hnb _)
  have hbL : Φ (strandArc 1 1) ∈ L := by
    rw [← turnArc_one]
    exact mem_outside hg hk hβ hsub one (hHt _ one) (turnArc_one ▸ hnb _)
  have hLc : IsClosed L := isClosed_outside hg hk hβ
  have hPβ : β.plusPoints = P := by simp [plusPoints_eq_of_agrees hβ, P]
  have hP : P ⊆ L := by
    intro x hx
    have hx' : x ∈ β.plusPoints := hPβ ▸ hx
    have := β.plusPoints_subset_image hx'
    rw [image_eq_of_agrees hβ] at this
    refine this.resolve_right fun ⟨p, ⟨hp, hpb⟩, e⟩ => ?_
    refine ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x.1).1 ?_
      (StatedTangle.isBoundaryPoint_of_mem_plusPoints hx')
    rw [← e]
    show (𝓡∂ 2).IsInteriorPoint (ψ (halfPlanePoint p))
    refine isInteriorPoint_of_isPositiveFrame (hψ.2.1.mdifferentiableAt (by simp)) (hψ.2.2 _) ?_
    rw [isInteriorPoint_halfPlane, val_halfPlanePoint hpb.1]
    have := le_of_mem_turnbackModel hp
    simp
    linarith
  -- the turnback
  have vβ : β.signValue = weight L P (jumps ![Φ (strandArc (-1) 1)] ![Φ (strandArc 1 1)]) := by
    have key := signValue_eq_weight (α := β) hg (fun _ : Fin 1 => turnArc) hLc (fun _ => hHt)
      (fun _ => injOn_turnArc) (fun _ => turnArc_zero ▸ haL) (fun _ => turnArc_one ▸ hbL)
      (fun _ => hk.2.2.2.mono_right (image_mono (hsub.trans inter_subset_right)))
      (Subsingleton.pairwise ..) ?_ (hPβ ▸ hP)
    · rw [key, hPβ, turnArc_zero, turnArc_one]
      congr 2 <;> funext j <;> rw [Matrix.cons_val_fin_one]
    · rw [image_eq_of_agrees hβ, turnbackModel_inter_halfBox, iUnion_const]
  have v₁ := signValue_strands hg hk (σ := 1) (.inl rfl) hA (by ext; simp [strandArc_zero.2]) hP
    haL hbL
  have v₂ := signValue_strands hg hk (σ := -1) (.inr rfl) hA' (by ext; simp [strandArc_zero.1]) hP
    haL hbL
  rw [v₁, v₂, vβ]
  exact weight_single haL hbL

end StatedCharacter

end Canon.Skein

end
