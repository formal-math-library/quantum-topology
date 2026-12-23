/-
Tests for disjoint unions and images of framed links.
-/
import Canon.Published2.FramedLinks.Operations
import Canon.Skein.FramedLink.Sanity
import Canon.Skein.Functoriality
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# Tests for operations on framed links

The examples are the round cylinders of `Skein.FramedLinkSanity` in the thickened plane.

* Disjoint unions: the points are those of both links, the union is commutative and associative
  with the empty link as neutral element, the numbers of components add up, and the unit cylinder
  and its translate by `3` have the stack of two cylinders as their union.  The class of the union
  is not determined by the classes of the parts.
* Images: the points are the images of the points; identity and composition; the image agrees
  with `Skein.FramedLink.map`; a translation moves the unit cylinder to the translated cylinder,
  and a constant map carries no cylinder to a framed link.
* Induced maps: they are functorial, and the one induced by the inclusion of the complement of an
  axis is not injective.
-/

namespace Published2.FramedLinks.OperationsSanity

open scoped Manifold ContDiff Topology
open Set Skein Skein.FramedLinkSanity

noncomputable section

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H'' M'']

/-- The isotopy class of a framed link. -/
abbrev isotopyClass (L : FramedLink I M) : LinkClass I M := Quotient.mk _ L

/-! ### Disjoint unions -/

/-- The points of the disjoint union are the points of both links. -/
theorem coe_disjointUnion (L₁ L₂ : FramedLink I M) (h : Disjoint (L₁ : Set M) L₂) :
    (disjointUnion L₁ L₂ h : Set M) = (L₁ : Set M) ∪ L₂ :=
  rfl

/-- The disjoint union is the union of the library. -/
theorem disjointUnion_eq_union [IsManifold I ∞ M] [T2Space M] (L₁ L₂ : FramedLink I M)
    (h : Disjoint (L₁ : Set M) L₂) : disjointUnion L₁ L₂ h = L₁.union L₂ :=
  FramedLink.ext (FramedLink.coe_ofSet (disjointUnion L₁ L₂ h).exists_bands).symm

/-- Disjoint unions are commutative. -/
theorem disjointUnion_comm (L₁ L₂ : FramedLink I M) (h : Disjoint (L₁ : Set M) L₂) :
    disjointUnion L₁ L₂ h = disjointUnion L₂ L₁ h.symm :=
  FramedLink.ext (union_comm _ _)

/-- Disjoint unions are associative. -/
theorem disjointUnion_assoc (L₁ L₂ L₃ : FramedLink I M) (h₁₂ : Disjoint (L₁ : Set M) L₂)
    (h₁₃ : Disjoint (L₁ : Set M) L₃) (h₂₃ : Disjoint (L₂ : Set M) L₃) :
    disjointUnion (disjointUnion L₁ L₂ h₁₂) L₃ (h₁₃.union_left h₂₃) =
      disjointUnion L₁ (disjointUnion L₂ L₃ h₂₃) (h₁₂.union_right h₁₃) :=
  FramedLink.ext (union_assoc _ _ _)

/-- The empty link is neutral. -/
theorem disjointUnion_empty [IsManifold I ∞ M] [T2Space M] (L : FramedLink I M) :
    disjointUnion L ∅ (disjoint_empty _) = L :=
  FramedLink.ext (union_empty _)

/-- The numbers of components add up. -/
theorem card_components_disjointUnion [T2Space M] (L₁ L₂ : FramedLink I M)
    (h : Disjoint (L₁ : Set M) L₂) :
    Nat.card (ConnectedComponents (disjointUnion L₁ L₂ h : Set M)) =
      Nat.card (ConnectedComponents (L₁ : Set M)) + Nat.card (ConnectedComponents (L₂ : Set M)) := by
  obtain ⟨n₁, b₁, hb₁, h₁⟩ := L₁.exists_bands
  obtain ⟨n₂, b₂, hb₂, h₂⟩ := L₂.exists_bands
  change (L₁ : Set M) = _ at h₁
  change (L₂ : Set M) = _ at h₂
  rw [card_connectedComponents_eq L₁ hb₁ h₁, card_connectedComponents_eq L₂ hb₂ h₂]
  refine card_connectedComponents_eq _ (hb₁.append hb₂ (by rwa [← h₁, ← h₂])) ?_
  rw [coe_disjointUnion, h₁, h₂, bandSet_append]

/-! ### Images -/

variable [IsManifold I' ∞ M'] [T2Space M']

/-- The points of the image are the images of the points. -/
theorem coe_pushforward (L : FramedLink I M) (f : M → M')
    (hf : ∀ᶠ x in 𝓝ˢ (L : Set M), ContMDiffAt I I' ∞ f x) (hinj : InjOn f L)
    (hd : ∀ x ∈ L, Function.Injective (mfderiv I I' f x))
    (hint : ∀ x ∈ L, I'.IsInteriorPoint (f x)) :
    (pushforward L f hf hinj hd hint : Set M') = f '' L :=
  rfl

/-- The image is the image of the library. -/
theorem pushforward_eq_map (L : FramedLink I M) (f : M → M')
    (hf : ∀ᶠ x in 𝓝ˢ (L : Set M), ContMDiffAt I I' ∞ f x) (hinj : InjOn f L)
    (hd : ∀ x ∈ L, Function.Injective (mfderiv I I' f x))
    (hint : ∀ x ∈ L, I'.IsInteriorPoint (f x)) : pushforward L f hf hinj hd hint = L.map f :=
  FramedLink.ext (FramedLink.coe_ofSet (pushforward L f hf hinj hd hint).exists_bands).symm

/-- The image of a disjoint union under a map that embeds a neighbourhood of it is the disjoint
union of the images. -/
theorem pushforward_disjointUnion (L₁ L₂ : FramedLink I M) (h : Disjoint (L₁ : Set M) L₂)
    {f : M → M'} (hf : ContMDiff I I' ∞ f) (hinj : Function.Injective f)
    (hd : ∀ x, Function.Injective (mfderiv I I' f x))
    (hint : ∀ x, I'.IsInteriorPoint (f x)) :
    pushforward (disjointUnion L₁ L₂ h) f (.of_forall hf) hinj.injOn (fun x _ => hd x)
        (fun x _ => hint x) =
      disjointUnion (pushforward L₁ f (.of_forall hf) hinj.injOn (fun x _ => hd x) fun x _ => hint x)
        (pushforward L₂ f (.of_forall hf) hinj.injOn (fun x _ => hd x) fun x _ => hint x)
        (disjoint_image_of_injective hinj h) :=
  FramedLink.ext (image_union f _ _)

/-! ### Induced maps of isotopy classes -/

/-- The induced map sends the class of a link to the class of its image. -/
theorem classMap_isotopyClass {f : M → M'} (hf : ContMDiff I I' ∞ f)
    (hinj : Function.Injective f) (hd : ∀ x, Function.Injective (mfderiv I I' f x))
    (hint : ∀ x, I.IsInteriorPoint x → I'.IsInteriorPoint (f x)) (L : FramedLink I M)
    {K : FramedLink I' M'} (hK : (K : Set M') = f '' L) :
    classMap f hf hinj hd hint (isotopyClass L) = isotopyClass K :=
  congrArg isotopyClass (FramedLink.ext hK.symm)

/-- The identity induces the identity. -/
theorem classMap_id [IsManifold I ∞ M] [T2Space M] (c : LinkClass I M) :
    classMap id contMDiff_id Function.injective_id
      (fun x => by rw [mfderiv_id]; exact Function.injective_id) (fun _ h => h) c = c := by
  obtain ⟨L, rfl⟩ := Quotient.exists_rep c
  exact classMap_isotopyClass _ _ _ _ L (image_id _).symm

/-- A composite induces the composite of the induced maps. -/
theorem classMap_comp [IsManifold I'' ∞ M''] [T2Space M''] {f : M → M'} {g : M' → M''}
    (hf : ContMDiff I I' ∞ f) (hinj : Function.Injective f)
    (hd : ∀ x, Function.Injective (mfderiv I I' f x))
    (hint : ∀ x, I.IsInteriorPoint x → I'.IsInteriorPoint (f x)) (hg : ContMDiff I' I'' ∞ g)
    (hginj : Function.Injective g) (hgd : ∀ x, Function.Injective (mfderiv I' I'' g x))
    (hgint : ∀ x, I'.IsInteriorPoint x → I''.IsInteriorPoint (g x)) (c : LinkClass I M) :
    classMap g hg hginj hgd hgint (classMap f hf hinj hd hint c) =
      classMap (g ∘ f) (hg.comp hf) (hginj.comp hinj)
        (fun x => by
          rw [mfderiv_comp x (hg.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))]
          exact (hgd _).comp (hd x))
        (fun x hx => hgint _ (hint x hx)) c := by
  obtain ⟨L, rfl⟩ := Quotient.exists_rep c
  exact (classMap_isotopyClass _ _ _ _ L (image_comp g f _).symm).symm

end General

/-! ### Examples -/

/-- The vertical translation of the thickened plane by `3`. -/
def shift (x : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ := (x.1, x.2 + 3)

/-- The translation is smooth. -/
theorem contMDiff_shift :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ shift :=
  contMDiff_fst.prodMk ((contDiff_id.add contDiff_const).contMDiff.comp contMDiff_snd)

/-- The differentials of the translation are injective. -/
theorem injective_mfderiv_shift (x : (ℝ × ℝ) × ℝ) : Function.Injective
    (mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) shift x) := by
  have h : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
      fun x : (ℝ × ℝ) × ℝ => (x.1, x.2 - 3) :=
    contMDiff_fst.prodMk ((contDiff_id.sub contDiff_const).contMDiff.comp contMDiff_snd)
  exact injective_mfderiv_of_leftInverse (contMDiff_shift.mdifferentiableAt (by simp))
    (h.mdifferentiableAt (by simp)) fun y => by simp [shift]

/-- The translation is injective. -/
theorem injective_shift : Function.Injective shift := fun x y h => by
  simpa [shift, Prod.ext_iff] using h

/-- The unit cylinder translated by `3`. -/
def upperCylinder : FramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ((ℝ × ℝ) × ℝ) :=
  pushforward unitCylinder shift (.of_forall contMDiff_shift) injective_shift.injOn
    (fun x _ => injective_mfderiv_shift x) fun _ _ => BoundarylessManifold.isInteriorPoint

/-- **The translated cylinder** lies over the unit circle, between the heights `2` and `4`. -/
theorem coe_upperCylinder :
    (upperCylinder : Set ((ℝ × ℝ) × ℝ)) = {x | x.1.1 ^ 2 + x.1.2 ^ 2 = 1 ∧ |x.2 - 3| ≤ 1} := by
  change shift '' _ = _
  rw [coe_unitCylinder]
  ext x
  constructor
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
    exact ⟨h1, by simpa [shift] using h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(x.1, x.2 - 3), ⟨h1, h2⟩, by simp [shift]⟩

/-- The cylinder and its translate are disjoint. -/
theorem disjoint_cylinders :
    Disjoint (unitCylinder : Set ((ℝ × ℝ) × ℝ)) upperCylinder := by
  rw [coe_unitCylinder, coe_upperCylinder]
  refine disjoint_left.2 fun x h h' => ?_
  linarith [(abs_le.1 h.2).2, (abs_le.1 h'.2).1]

/-- **The disjoint union of the cylinder and its translate** is the stack of two cylinders. -/
theorem disjointUnion_cylinders :
    disjointUnion unitCylinder upperCylinder disjoint_cylinders = cylinderStack 2 := by
  refine FramedLink.ext ?_
  rw [coe_disjointUnion, coe_unitCylinder, coe_upperCylinder, coe_cylinderStack]
  ext x
  simp only [mem_union, mem_ofPred_eq, Fin.exists_fin_two]
  constructor
  · rintro (h | h)
    · exact ⟨h.1, .inl (by simpa using h.2)⟩
    · exact ⟨h.1, .inr (by simpa using h.2)⟩
  · rintro ⟨h, h' | h'⟩
    · exact .inl ⟨h, by simpa using h'⟩
    · exact .inr ⟨h, by simpa using h'⟩

/-- The translated cylinder has the class of the cylinder. -/
theorem isotopyClass_upperCylinder : isotopyClass upperCylinder = isotopyClass unitCylinder :=
  Quotient.sound (isotopic_of_coe_eq_cylinder (a := 2) (b := 4) (a' := -1) (b' := 1)
    (by norm_num) (by norm_num)
    (coe_upperCylinder.trans (by
      ext x
      simp only [mem_ofPred_eq, mem_Icc, abs_le]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩))
    (coe_unitCylinder.trans (by
      ext x
      simp only [mem_ofPred_eq, mem_Icc, abs_le])))

/-- A map that is constant on the cylinder carries it to no framed link. -/
theorem not_exists_coe_eq_image_const (x₀ : (ℝ × ℝ) × ℝ) :
    ¬ ∃ K : FramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ((ℝ × ℝ) × ℝ),
      (K : Set ((ℝ × ℝ) × ℝ)) = (fun _ => x₀) '' (unitCylinder : Set ((ℝ × ℝ) × ℝ)) := by
  rintro ⟨K, hK⟩
  refine coe_ne_singleton K x₀ (hK.trans (Nonempty.image_const ⟨((1, 0), 0), ?_⟩ x₀))
  rw [coe_unitCylinder]
  norm_num

/-- In the plane the disjoint union with the empty link on the left is the link. -/
theorem empty_disjointUnion (L : FramedLink 𝓘(ℝ, ℂ) ℂ)
    (h : Disjoint ((∅ : FramedLink 𝓘(ℝ, ℂ) ℂ) : Set ℂ) L) : disjointUnion ∅ L h = L :=
  FramedLink.ext (empty_union _)

/-- **The horizontal embedding of the plane** in the thickened plane, which raises the dimension,
carries a link with a point to a link with a point. -/
theorem pushforward_horizontal_ne_empty {L : FramedLink 𝓘(ℝ, ℂ) ℂ} (hL : (L : Set ℂ).Nonempty)
    (hf : ∀ᶠ z in 𝓝ˢ (L : Set ℂ),
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℝ) ∞ (fun z : ℂ => (z, (0 : ℝ))) z)
    (hinj : InjOn (fun z : ℂ => (z, (0 : ℝ))) L)
    (hd : ∀ z ∈ L, Function.Injective
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℝ) (fun z : ℂ => (z, (0 : ℝ))) z))
    (hint : ∀ z ∈ L, 𝓘(ℝ, ℂ × ℝ).IsInteriorPoint ((z, 0) : ℂ × ℝ)) :
    pushforward L (fun z => (z, 0)) hf hinj hd hint ≠ ∅ := fun h => by
  have h1 := hL.image fun z : ℂ => (z, (0 : ℝ))
  rw [← coe_pushforward L _ hf hinj hd hint, h] at h1
  exact not_nonempty_empty h1

/-- The map induced by this embedding does not send the class of a link with a point to the class
of the empty link. -/
theorem classMap_horizontal_ne_empty {L : FramedLink 𝓘(ℝ, ℂ) ℂ} (hL : (L : Set ℂ).Nonempty)
    (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℝ) ∞ fun z : ℂ => (z, (0 : ℝ)))
    (hinj : Function.Injective fun z : ℂ => (z, (0 : ℝ)))
    (hd : ∀ z, Function.Injective
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℝ) (fun z : ℂ => (z, (0 : ℝ))) z))
    (hint : ∀ z : ℂ, 𝓘(ℝ, ℂ).IsInteriorPoint z → 𝓘(ℝ, ℂ × ℝ).IsInteriorPoint ((z, 0) : ℂ × ℝ)) :
    classMap (fun z => (z, 0)) hf hinj hd hint (Quotient.mk _ L) ≠ Quotient.mk _ ∅ := fun h =>
  pushforward_horizontal_ne_empty hL (.of_forall hf) hinj.injOn (fun x _ => hd x)
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (isotopic_empty_iff.1 (Quotient.exact h))

/-- **The map induced by an inclusion need not be injective**: the cylinder around the vertical
axis and the cylinder beside it are not isotopic in the complement of the axis, but they are in
the whole thickened plane. -/
theorem not_injective_classMap_axisComplement :
    ¬ Function.Injective (classMap (I := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ))
      (Subtype.val : axisComplement → ℂ × ℝ) contMDiff_subtype_val Subtype.val_injective
      (fun x => by
        rw [Manifold.mfderiv_opens_subtype_val]
        exact Function.injective_id) fun _ _ => BoundarylessManifold.isInteriorPoint) := by
  obtain ⟨⟨L, hL⟩, L', hL'⟩ := exists_val_image_eq_cylinder_axisComplement
  intro h
  refine not_isotopic_cylinder_axisComplement hL hL' (Quotient.exact (h ?_))
  exact Quotient.sound (isotopic_cylinder_thickenedPlane hL hL')

/-- **The class of a disjoint union is not determined by the classes of its parts.**  In the plane
the annulus `3 ≤ ‖z‖ ≤ 4` can be moved to `1 ≤ ‖z - 10‖ ≤ 2`, but not in the complement of the
annulus `1 ≤ ‖z‖ ≤ 2`. -/
theorem exists_isotopyClass_disjointUnion_ne :
    ∃ (A B C : FramedLink 𝓘(ℝ, ℂ) ℂ) (hB : Disjoint (A : Set ℂ) B) (hC : Disjoint (A : Set ℂ) C),
      isotopyClass B = isotopyClass C ∧
        isotopyClass (disjointUnion A B hB) ≠ isotopyClass (disjointUnion A C hC) := by
  have hb : ∀ (c : ℂ) (ρ₁ ρ₂ : ℝ), 0 < ρ₁ → ρ₁ < ρ₂ →
      IsBandFamily 𝓘(ℝ, ℂ) fun _ : Fin 1 => PlanarAnnuli.annulusBand c ρ₁ ρ₂ := fun c ρ₁ ρ₂ h h' =>
    PlanarAnnuli.isBandFamily_annuli (fun _ => h) (fun _ => h') fun i j _ _ _ _ _ =>
      Subsingleton.elim i j
  have hs : ∀ (c : ℂ) (ρ₁ ρ₂ : ℝ), 0 < ρ₁ → ρ₁ < ρ₂ →
      bandSet (fun _ : Fin 1 => PlanarAnnuli.annulusBand c ρ₁ ρ₂) =
        {z | ρ₁ ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ ρ₂} := fun c ρ₁ ρ₂ h h' => by
    rw [← PlanarAnnuli.image_annulusBand c h h']
    ext z
    constructor
    · rintro ⟨-, s, t, ht, rfl⟩
      exact ⟨(s, t), ⟨mem_univ _, abs_le.1 ht⟩, rfl⟩
    · rintro ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
      exact ⟨0, s, t, abs_le.2 ht, rfl⟩
  let A : FramedLink 𝓘(ℝ, ℂ) ℂ := ⟨_, 1, _, hb 0 1 2 one_pos one_lt_two, rfl⟩
  let B : FramedLink 𝓘(ℝ, ℂ) ℂ := ⟨_, 1, _, hb 0 3 4 (by norm_num) (by norm_num), rfl⟩
  let C : FramedLink 𝓘(ℝ, ℂ) ℂ := ⟨_, 1, _, hb 10 1 2 one_pos one_lt_two, rfl⟩
  have hA : (A : Set ℂ) = {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} := (hs 0 1 2 one_pos one_lt_two).trans (by simp)
  have hB : (B : Set ℂ) = {z | 3 ≤ ‖z‖ ∧ ‖z‖ ≤ 4} :=
    (hs 0 3 4 (by norm_num) (by norm_num)).trans (by simp)
  have hC : (C : Set ℂ) = {z | 1 ≤ ‖z - 10‖ ∧ ‖z - 10‖ ≤ 2} := hs 10 1 2 one_pos one_lt_two
  refine ⟨A, B, C, ?_, ?_, ?_, fun h => ?_⟩
  · rw [hA, hB]
    exact disjoint_left.2 fun z h h' => by linarith [h.2, h'.1]
  · rw [hA, hC]
    refine disjoint_left.2 fun z h h' => ?_
    have h1 := norm_sub_norm_le (10 : ℂ) z
    rw [norm_sub_rev (10 : ℂ) z] at h1
    have h2 : ‖(10 : ℂ)‖ = 10 := by simp
    linarith [h.2, h'.2]
  · refine Quotient.sound (FramedLink.BandIsotopic.isotopic ⟨1, fun u _ =>
      PlanarAnnuli.annulusBand (10 * u) (3 - 2 * u) (4 - 2 * u), fun _ => ?_, fun u hu => ?_, ?_, ?_⟩)
    · have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
          PlanarAnnuli.radius (3 - 2 * p.1) (4 - 2 * p.1) p.2.2 := by
        unfold PlanarAnnuli.radius
        fun_prop
      exact (((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst)).add
        ((Complex.ofRealCLM.contDiff.comp h1).mul
          (CircleBand.contDiff_curve.comp (contDiff_fst.comp contDiff_snd))))).contMDiff
    · exact hb _ _ _ (by linarith [hu.2]) (by linarith)
    · change bandSet (fun _ : Fin 1 => PlanarAnnuli.annulusBand 0 3 4) = _
      simp
    · change bandSet (fun _ : Fin 1 => PlanarAnnuli.annulusBand 10 1 2) = _
      norm_num
  · exact (not_isotopic_concentric_sideBySide (by rw [coe_disjointUnion, hA, hB])
      (by rw [coe_disjointUnion, hA, hC])).2.2 (Quotient.exact h)

end

end Published2.FramedLinks.OperationsSanity
