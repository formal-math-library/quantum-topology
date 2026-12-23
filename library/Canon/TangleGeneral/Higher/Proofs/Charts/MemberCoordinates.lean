import Canon.TangleGeneral.Higher.Proofs.Charts.Basic
import Canon.TangleGeneral.Higher.Proofs.Cap.Straight.Lift

/-!
# Coordinates of the members near a compact part of one of them

Let functions of the positions be coordinates of the member of a family at a parameter, inverse to
a parametrisation of it.  Then near any compact part they are coordinates of all members nearby:
the points there are a smooth function of these coordinates and of the parameter together.  So a
parametrisation of a member extends, near compact parts, to the parameters nearby.

## Main results

* `TangleGeneral.Higher.bijective_domRestrict_verticalSpace`: coordinates of a member.
* `TangleGeneral.Higher.exists_memberCoordinates`: coordinates of the members nearby.
-/

open Set Filter Metric Function HigherBord
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Higher

variable {n d l : ℕ} {K : Fin d → ℕ}

/-- Functions inverse to a parametrisation of a member near a point have bijective differential on
the vertical space there. -/
theorem bijective_domRestrict_verticalSpace (σ : PBordSimplex 0 n d K l) {s : ExtSimplex l}
    {D : Set (Fin n → ℝ)} (hD : IsOpen D) {φ : (Fin n → ℝ) → Fin d → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ D) (hM : ∀ e ∈ D, ((0 : Fin 0 → ℝ), φ e, s) ∈ σ.M)
    {g : (Fin d → ℝ) → Fin n → ℝ} {e : Fin n → ℝ} (he : e ∈ D)
    (hg : DifferentiableAt ℝ g (φ e)) (hgφ : ∀ u ∈ D, g (φ u) = u) :
    Bijective (((fderiv ℝ g (φ e)).comp
      (ContinuousLinearMap.snd ℝ (Fin 0 → ℝ) (Fin d → ℝ))).toLinearMap.domRestrict
        (verticalSpace σ.M ((0 : Fin 0 → ℝ), φ e, s))) := by
  set L := fderiv ℝ φ e
  have hd : HasFDerivAt φ L e :=
    ((hφ.contDiffAt (hD.mem_nhds he)).differentiableAt (by simp)).hasFDerivAt
  have hid : ∀ w, fderiv ℝ g (φ e) (L w) = w := fun w ↦
    DFunLike.congr_fun (((hg.hasFDerivAt.comp e hd).congr_of_eventuallyEq
      (eventually_of_mem (hD.mem_nhds he) fun u hu ↦ (hgφ u hu).symm)).unique (hasFDerivAt_id e)) w
  have hmem : ∀ w, ((0 : Fin 0 → ℝ), L w) ∈ verticalSpace σ.M ((0 : Fin 0 → ℝ), φ e, s) :=
    fun w ↦ by
      have hline : HasDerivAt (fun t : ℝ ↦ e + t • w) w 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add e
      have h₁ : HasDerivAt (fun t : ℝ ↦ φ (e + t • w)) (L w) 0 :=
        hd.comp_hasDerivAt_of_eq 0 hline (by simp)
      show (((0 : Fin 0 → ℝ), L w, 0) : HigherBord.Ambient 0 d l) ∈ tangentSpace _ _
      refine mem_tangentSpace_of_hasDerivAt ((hasDerivAt_const (0 : ℝ) (0 : Fin 0 → ℝ)).prodMk
        (h₁.prodMk (hasDerivAt_const 0 s.1))) (by simp [Total.toAmbient]) ?_
      filter_upwards [hline.continuousAt.preimage_mem_nhds (hD.mem_nhds (by simpa using he))]
        with t ht
      exact ⟨_, hM _ ht, rfl⟩
  let T : (Fin n → ℝ) →ₗ[ℝ] verticalSpace σ.M ((0 : Fin 0 → ℝ), φ e, s) :=
    LinearMap.codRestrict _ ((LinearMap.inr ℝ (Fin 0 → ℝ) (Fin d → ℝ)).comp L.toLinearMap) hmem
  have hT : Injective T := fun u v huv ↦ by
    have h : L u = L v := congrArg (fun z ↦ (z : (Fin 0 → ℝ) × (Fin d → ℝ)).2)
      (congrArg Subtype.val huv)
    rw [← hid u, h, hid v]
  have hsurj : Surjective T := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [σ.finrank_verticalSpace (hM e he), Module.finrank_fin_fun])).1 hT
  refine ⟨fun a b hab ↦ ?_, fun w ↦ ⟨T w, hid w⟩⟩
  obtain ⟨u, rfl⟩ := hsurj a
  obtain ⟨v, rfl⟩ := hsurj b
  exact congrArg T ((hid u).symm.trans (hab.trans (hid v)))

/-- Coordinates of a member near a point are coordinates of the members nearby: the points near
it are one smooth function of the coordinates and the parameter. -/
theorem exists_memberCoordinates_point (σ : PBordSimplex 0 n d K l) {x : Total 0 d l}
    (hx : x ∈ σ.M) {V₀ : Set (Fin d → ℝ)} (hV₀ : IsOpen V₀) (hxV : x.2.1 ∈ V₀)
    {g : (Fin d → ℝ) → Fin n → ℝ} (hg : ContDiffOn ℝ ∞ g V₀)
    (hbij : Bijective (((fderiv ℝ g x.2.1).comp
      (ContinuousLinearMap.snd ℝ (Fin 0 → ℝ) (Fin d → ℝ))).toLinearMap.domRestrict
        (verticalSpace σ.M x))) :
    ∃ (N : Set ((Fin n → ℝ) × (Fin (l + 1) → ℝ))) (Y : Set (Total 0 d l))
      (χ : (Fin n → ℝ) × (Fin (l + 1) → ℝ) → Fin d → ℝ),
      IsOpen N ∧ (g x.2.1, x.2.2.1) ∈ N ∧ IsOpen Y ∧ x ∈ Y ∧ ContDiffOn ℝ ∞ χ N ∧
      χ (g x.2.1, x.2.2.1) = x.2.1 ∧
      (∀ q ∈ N, χ q ∈ V₀ ∧ g (χ q) = q.1 ∧ ((0 : Fin 0 → ℝ), χ q, toSimplex q.2) ∈ σ.M) ∧
      InjOn (fun y : Total 0 d l ↦ (g y.2.1, y.2.2)) (σ.M ∩ Y) := by
  set q : (Fin 0 → ℝ) × (Fin d → ℝ) →L[ℝ] Fin n → ℝ :=
    (fderiv ℝ g x.2.1).comp (ContinuousLinearMap.snd ℝ _ _)
  obtain ⟨δ, ε, Φ, h⟩ := exists_isSheetChart σ hx q hbij
  set b₀ : (Fin n → ℝ) × (Fin (l + 1) → ℝ) := (q (x.1, x.2.1), x.2.2.1)
  set U : Set ((Fin n → ℝ) × (Fin (l + 1) → ℝ)) := ball b₀ ε ∩ (fun b ↦ (Φ b).2) ⁻¹' V₀
  have hU : IsOpen U :=
    (continuous_snd.comp_continuousOn h.contDiffOn.continuousOn).isOpen_inter_preimage
      isOpen_ball hV₀
  have hb₀ : b₀ ∈ U := ⟨mem_ball_self h.pos, by
    show (Φ b₀).2 ∈ V₀
    rw [h.apply_centre]
    exact hxV⟩
  -- the coordinates on the graph
  let f : (Fin n → ℝ) × (Fin (l + 1) → ℝ) → (Fin n → ℝ) × (Fin (l + 1) → ℝ) :=
    fun b ↦ (g (Φ b).2, b.2)
  have hf : ContDiffOn ℝ ∞ f U :=
    (hg.comp ((contDiff_snd.comp_contDiffOn h.contDiffOn).mono inter_subset_left)
      fun b hb ↦ hb.2).prodMk contDiff_snd.contDiffOn
  have hf₀ : f b₀ = (g x.2.1, x.2.2.1) := by simp [f, b₀, h.apply_centre]
  have hd : HasFDerivAt f ((((fderiv ℝ g x.2.1).comp
      (ContinuousLinearMap.snd ℝ (Fin 0 → ℝ) (Fin d → ℝ))).comp (fderiv ℝ Φ b₀)).prod
        (ContinuousLinearMap.snd ℝ _ _)) b₀ := by
    have hg' : HasFDerivAt g (fderiv ℝ g x.2.1) (Φ b₀).2 := by
      rw [h.apply_centre]
      exact ((hg.contDiffAt (hV₀.mem_nhds hxV)).differentiableAt (by simp)).hasFDerivAt
    exact (hg'.comp b₀
      (hasFDerivAt_snd.comp b₀ (h.differentiableAt hb₀.1).hasFDerivAt)).prodMk hasFDerivAt_snd
  have hinj : Injective (fderiv ℝ f b₀) := by
    rw [hd.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun w hw ↦ ?_
    obtain ⟨h₁, h₂⟩ := Prod.mk_eq_zero.1 hw
    obtain ⟨u, v⟩ := w
    obtain rfl : v = 0 := h₂
    have hu : q (chartVelocity Φ b₀ u) = 0 := h₁
    rw [h.proj_velocity hb₀.1] at hu
    simp [hu]
  obtain ⟨Vb, Wb, inv, hVb, hb₀V, hVbU, hWb, hWb₀, hinv, hleft, hright⟩ :=
    exists_smoothLocalInverse hU hf hb₀
      ⟨hinj, (LinearMap.injective_iff_surjective (f := (fderiv ℝ f b₀).toLinearMap)).1 hinj⟩
  -- the projection of the parameters
  let ρ : (Fin n → ℝ) × (Fin (l + 1) → ℝ) → (Fin n → ℝ) × (Fin (l + 1) → ℝ) :=
    fun b ↦ (b.1, (toSimplex b.2).1)
  have hρ : ContDiff ℝ ∞ ρ := contDiff_fst.prodMk (contDiff_toSimplex.comp contDiff_snd)
  have hρx : ρ (g x.2.1, x.2.2.1) = f b₀ := by rw [hf₀]; simp [ρ]
  let P : Total 0 d l → (Fin n → ℝ) × (Fin (l + 1) → ℝ) := fun y ↦ (q (y.1, y.2.1), y.2.2.1)
  have hP : Continuous P := (q.continuous.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
    (continuous_subtype_val.comp continuous_snd.snd)
  refine ⟨ρ ⁻¹' Wb, P ⁻¹' Vb ∩ {y | dist (y.1, y.2.1) (x.1, x.2.1) < δ},
    fun b ↦ (Φ (inv (ρ b))).2, hWb.preimage hρ.continuous,
    by show ρ _ ∈ Wb; rw [hρx]; exact hWb₀,
    (hVb.preimage hP).inter (isOpen_lt ((continuous_fst.prodMk continuous_snd.fst).dist
      continuous_const) continuous_const),
    ⟨hb₀V, by simpa using h.pos.trans_le h.le⟩,
    contDiff_snd.comp_contDiffOn (h.contDiffOn.comp (hinv.comp hρ.contDiffOn fun b hb ↦ hb)
      fun b hb ↦ (hVbU (hright _ hb).1).1), ?_, fun b hb ↦ ?_, ?_⟩
  · show (Φ (inv (ρ _))).2 = _
    rw [hρx, (hleft b₀ hb₀V).2, h.apply_centre]
  · obtain ⟨hbV, he⟩ := hright _ hb
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 he
    refine ⟨(hVbU hbV).2, e₁, ?_⟩
    have e : inv (ρ b) = ((inv (ρ b)).1, (toSimplex b.2).1) := Prod.ext rfl e₂
    have hm := h.apply_mem (inv (ρ b)).1 (toSimplex b.2) (e ▸ (hVbU hbV).1)
    rw [← e] at hm
    rwa [Subsingleton.elim (0 : Fin 0 → ℝ) (Φ (inv (ρ b))).1]
  · rintro y ⟨hy, hyV, hyd⟩ z ⟨hz, hzV, hzd⟩ he
    have ey := (h.mem_iff y (hVbU hyV).1 hyd).1 hy
    have ez := (h.mem_iff z (hVbU hzV).1 hzd).1 hz
    have e' : f (P y) = f (P z) := by
      show (g (Φ (P y)).2, y.2.2.1) = (g (Φ (P z)).2, z.2.2.1)
      rw [← ey, ← ez]
      exact Prod.ext (congrArg Prod.fst he :) (congrArg Subtype.val (congrArg Prod.snd he :))
    have hPP : P y = P z := by rw [← (hleft _ hyV).2, e', (hleft _ hzV).2]
    have e'' : (y.1, y.2.1) = (z.1, z.2.1) := ey.trans ((congrArg Φ hPP).trans ez.symm)
    exact Prod.ext (congrArg Prod.fst e'' :)
      (Prod.ext (congrArg Prod.snd e'' :) (congrArg Prod.snd he :))

/-- **Coordinates of the members nearby**: functions inverse to a parametrisation `φ₀` of the
member at `s₀` are, near the values at a compact set, coordinates of all members nearby. -/
theorem exists_memberCoordinates (σ : PBordSimplex 0 n d K l) {s₀ : ExtSimplex l}
    {D₀ : Set (Fin n → ℝ)} (hD₀ : IsOpen D₀) {φ₀ : (Fin n → ℝ) → Fin d → ℝ}
    (hφ₀ : ContDiffOn ℝ ∞ φ₀ D₀) (hM₀ : ∀ e ∈ D₀, ((0 : Fin 0 → ℝ), φ₀ e, s₀) ∈ σ.M)
    {V₀ : Set (Fin d → ℝ)} (hV₀ : IsOpen V₀) {g : (Fin d → ℝ) → Fin n → ℝ}
    (hg : ContDiffOn ℝ ∞ g V₀) (hgφ : ∀ e ∈ D₀, φ₀ e ∈ V₀ ∧ g (φ₀ e) = e)
    {C : Set (Fin n → ℝ)} (hC : IsCompact C) (hCD : C ⊆ D₀) :
    ∃ (B : Set ((Fin n → ℝ) × (Fin (l + 1) → ℝ))) (V : Set ((Fin d → ℝ) × (Fin (l + 1) → ℝ)))
      (ψ : (Fin n → ℝ) × (Fin (l + 1) → ℝ) → Fin d → ℝ),
      IsOpen B ∧ IsOpen V ∧ (∀ z ∈ V, z.1 ∈ V₀) ∧ ContDiffOn ℝ ∞ ψ B ∧
      (∀ e ∈ C, (e, s₀.1) ∈ B ∧ (φ₀ e, s₀.1) ∈ V) ∧
      (∀ q ∈ B, ψ q ∈ V₀ ∧ g (ψ q) = q.1) ∧
      (∀ (y : Fin d → ℝ) (s : ExtSimplex l),
        (((0 : Fin 0 → ℝ), y, s) ∈ σ.M ∧ (y, s.1) ∈ V) ↔ ∃ e, (e, s.1) ∈ B ∧ ψ (e, s.1) = y) ∧
      ∀ q ∈ B, q.2 = s₀.1 → q.1 ∈ D₀ ∧ ψ q = φ₀ q.1 := by
  classical
  let x : (Fin n → ℝ) → Total 0 d l := fun e ↦ ((0 : Fin 0 → ℝ), φ₀ e, s₀)
  have hpt : ∀ e ∈ D₀, ∃ (N : Set ((Fin n → ℝ) × (Fin (l + 1) → ℝ))) (Y : Set (Total 0 d l))
      (χ : (Fin n → ℝ) × (Fin (l + 1) → ℝ) → Fin d → ℝ),
      IsOpen N ∧ (e, s₀.1) ∈ N ∧ IsOpen Y ∧ x e ∈ Y ∧ ContDiffOn ℝ ∞ χ N ∧
      χ (e, s₀.1) = φ₀ e ∧
      (∀ q ∈ N, χ q ∈ V₀ ∧ g (χ q) = q.1 ∧ ((0 : Fin 0 → ℝ), χ q, toSimplex q.2) ∈ σ.M) ∧
      InjOn (fun y : Total 0 d l ↦ (g y.2.1, y.2.2)) (σ.M ∩ Y) := fun e he ↦ by
    simpa only [x, (hgφ e he).2] using exists_memberCoordinates_point σ (x := x e) (hM₀ e he)
      hV₀ (hgφ e he).1 hg (bijective_domRestrict_verticalSpace σ hD₀ hφ₀ hM₀ he
        ((hg.contDiffAt (hV₀.mem_nhds (hgφ e he).1)).differentiableAt (by simp))
        fun u hu ↦ (hgφ u hu).2)
  -- injectivity near the compact part
  let Θ : σ.M → (Fin n → ℝ) × ExtSimplex l := fun y ↦ (g y.1.2.1, y.1.2.2)
  let Z : Set σ.M := Subtype.val ⁻¹' (x '' C)
  have hxC : IsCompact (x '' C) := hC.image_of_continuousOn
    (continuousOn_const.prodMk ((hφ₀.continuousOn.mono hCD).prodMk continuousOn_const))
  have hZ : IsCompact Z := Subtype.isCompact_iff.2 <| by
    rwa [image_preimage_eq_of_subset]
    rintro _ ⟨e, he, rfl⟩
    exact ⟨⟨x e, hM₀ e (hCD he)⟩, rfl⟩
  obtain ⟨T, hT, hZT, hTinj⟩ := Set.InjOn.exists_isOpen_superset (f := Θ) (s := Z) (by
      rintro ⟨_, hy⟩ ⟨e, he, rfl⟩ ⟨_, hy'⟩ ⟨e', he', rfl⟩ h
      have : g (φ₀ e) = g (φ₀ e') := congrArg Prod.fst h
      rw [(hgφ e (hCD he)).2, (hgφ e' (hCD he')).2] at this
      exact Subtype.ext (congrArg x this)) hZ
    (by
      rintro ⟨_, hy⟩ ⟨e, he, rfl⟩
      exact ((hg.continuousOn.continuousAt (hV₀.mem_nhds (hgφ e (hCD he)).1) :
        ContinuousAt g (((0 : Fin 0 → ℝ), φ₀ e, s₀) : Total 0 d l).2.1).comp
          (f := fun z : σ.M ↦ z.1.2.1) (x := ⟨x e, hy⟩)
            (continuous_snd.fst.comp continuous_subtype_val).continuousAt).prodMk
        (continuous_snd.snd.comp continuous_subtype_val).continuousAt)
    (by
      rintro ⟨_, hy⟩ ⟨e, he, rfl⟩
      obtain ⟨-, Y, -, -, -, hY, hxY, -, -, -, hinj⟩ := hpt e (hCD he)
      exact ⟨Subtype.val ⁻¹' Y, (hY.preimage continuous_subtype_val).mem_nhds hxY,
        fun y hy y' hy' h ↦ Subtype.ext (hinj ⟨y.2, hy⟩ ⟨y'.2, hy'⟩ h)⟩)
  obtain ⟨T', hT', rfl⟩ := isOpen_induced_iff.1 hT
  let j : (Fin d → ℝ) × (Fin (l + 1) → ℝ) → Total 0 d l :=
    fun z ↦ ((0 : Fin 0 → ℝ), z.1, toSimplex z.2)
  have hj : Continuous j := continuous_const.prodMk
    (continuous_fst.prodMk (continuous_toSimplex.comp continuous_snd))
  have hjs : ∀ (y : Fin d → ℝ) (s : ExtSimplex l), j (y, s.1) = ((0 : Fin 0 → ℝ), y, s) :=
    fun y s ↦ by simp [j]
  set V₁ : Set ((Fin d → ℝ) × (Fin (l + 1) → ℝ)) := j ⁻¹' T' ∩ V₀ ×ˢ univ
  have hV₁ : IsOpen V₁ := (hT'.preimage hj).inter (hV₀.prod isOpen_univ)
  let Sol : (Fin n → ℝ) × (Fin (l + 1) → ℝ) → (Fin d → ℝ) → Prop := fun b y ↦
    ((0 : Fin 0 → ℝ), y, toSimplex b.2) ∈ σ.M ∧ (y, b.2) ∈ V₁ ∧ g y = b.1
  have huniq : ∀ b y y', Sol b y → Sol b y' → y = y' := fun b y y' h h' ↦ by
    have := hTinj (x₁ := ⟨_, h.1⟩) (x₂ := ⟨_, h'.1⟩) h.2.1.1 h'.2.1.1
      (Prod.ext (h.2.2.trans h'.2.2.symm) rfl)
    exact congrArg (fun z : σ.M ↦ z.1.2.1) this
  let ψ : (Fin n → ℝ) × (Fin (l + 1) → ℝ) → Fin d → ℝ :=
    fun b ↦ if h : ∃ y, Sol b y then h.choose else 0
  have hψ : ∀ b y, Sol b y → ψ b = y := fun b y h ↦ by
    rw [show ψ b = (⟨y, h⟩ : ∃ y, Sol b y).choose from dif_pos _]
    exact huniq b _ _ (⟨y, h⟩ : ∃ y, Sol b y).choose_spec h
  let D₁ : Set (Fin n → ℝ) := D₀ ∩ (fun e ↦ (φ₀ e, s₀.1)) ⁻¹' V₁
  have hD₁ : IsOpen D₁ := (hφ₀.continuousOn.prodMk continuousOn_const).isOpen_inter_preimage hD₀ hV₁
  let B : Set ((Fin n → ℝ) × (Fin (l + 1) → ℝ)) := {b | ∃ N, IsOpen N ∧ b ∈ N ∧
    ∃ χ, ContDiffOn ℝ ∞ χ N ∧ ∀ b' ∈ N, Sol b' (χ b')} ∩ D₁ ×ˢ univ
  have hB : IsOpen B := by
    refine IsOpen.inter (isOpen_iff_forall_mem_open.2 ?_) (hD₁.prod isOpen_univ)
    rintro b ⟨N, hN, hbN, hχ⟩
    exact ⟨N, fun b' hb' ↦ ⟨N, hN, hb', hχ⟩, hN, hbN⟩
  have hsol : ∀ b ∈ B, Sol b (ψ b) := fun b hb ↦ by
    obtain ⟨⟨N, -, hbN, χ, -, hχ⟩, -⟩ := hb
    rw [hψ b _ (hχ b hbN)]
    exact hχ b hbN
  set V : Set ((Fin d → ℝ) × (Fin (l + 1) → ℝ)) := V₁ ∩ (fun z ↦ (g z.1, z.2)) ⁻¹' B
  have hV : IsOpen V :=
    ((hg.continuousOn.comp continuous_fst.continuousOn fun z hz ↦ hz.2.1).prodMk
      continuousOn_snd).isOpen_inter_preimage hV₁ hB
  refine ⟨B, V, ψ, hB, hV, fun z hz ↦ hz.1.2.1, fun b hb ↦ ?_, fun e he ↦ ?_,
    fun b hb ↦ ⟨(hsol b hb).2.1.2.1, (hsol b hb).2.2⟩,
    fun y s ↦ ⟨fun ⟨hy, hyV⟩ ↦ ⟨g y, hyV.2, hψ _ _ ⟨?_, hyV.1, rfl⟩⟩, ?_⟩, fun b hb hbs ↦ ?_⟩
  · obtain ⟨⟨N, hN, hbN, χ, hχ, hχsol⟩, -⟩ := hb
    exact ((hχ.contDiffAt (hN.mem_nhds hbN)).congr_of_eventuallyEq
      (eventually_of_mem (hN.mem_nhds hbN) fun b' hb' ↦ hψ _ _ (hχsol b' hb'))).contDiffWithinAt
  · obtain ⟨N, -, χ, hN, heN, -, -, hχ, hχe, hχprop, -⟩ := hpt e (hCD he)
    have heV₁ : (φ₀ e, s₀.1) ∈ V₁ := ⟨by
      show j _ ∈ T'
      rw [hjs]
      exact hZT (show (⟨x e, hM₀ e (hCD he)⟩ : σ.M) ∈ Z from ⟨e, he, rfl⟩),
      (hgφ e (hCD he)).1, trivial⟩
    have heB : (e, s₀.1) ∈ B := ⟨⟨N ∩ (fun b ↦ (χ b, b.2)) ⁻¹' V₁,
      (hχ.continuousOn.prodMk continuousOn_snd).isOpen_inter_preimage hN hV₁,
      ⟨heN, by show (χ _, _) ∈ V₁; rw [hχe]; exact heV₁⟩, χ, hχ.mono inter_subset_left,
      fun b' hb' ↦ ⟨(hχprop b' hb'.1).2.2, hb'.2, (hχprop b' hb'.1).2.1⟩⟩,
      ⟨hCD he, heV₁⟩, trivial⟩
    exact ⟨heB, heV₁, by show (g (φ₀ e), s₀.1) ∈ B; rwa [(hgφ e (hCD he)).2]⟩
  · rwa [toSimplex_val]
  · rintro ⟨e, he, rfl⟩
    obtain ⟨h₁, h₂, h₃⟩ := hsol _ he
    rw [toSimplex_val] at h₁
    exact ⟨h₁, h₂, by show (g (ψ (e, s.1)), s.1) ∈ B; rwa [h₃]⟩
  · obtain ⟨-, ⟨hD, hDV⟩, -⟩ := id hb
    refine ⟨hD, hψ b _ ⟨?_, hbs.symm ▸ hDV, (hgφ _ hD).2⟩⟩
    rw [hbs, toSimplex_val]
    exact hM₀ _ hD

end TangleGeneral.Higher
