/-
Bijections of a thickened circle extend over the boundary of a product of two discs.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.MarkedSphere.Annulus.Torus
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.InteriorChart

/-!
# Capping a thickened circle

The boundary of a product `A × D` of two discs is `RA × D` and the solid torus `A × RB`.  A
bijection of `RA × D` with another such piece that keeps one meridian disc and a division of the
circle `RA` carries the torus `RA × RB` onto the torus, the two meridians and arcs onto their
counterparts, and extends to the boundaries of the products when the longitude does not turn.

## Main results

* `Canon.MarkedSphere.isPLCell_prod`: an interval times a cell.
* `Canon.MarkedSphere.image_torus`: the torus goes onto the torus.
* `Canon.MarkedSphere.exists_loop_division`: a circle made of two closed sets meeting in two points.
* `Canon.MarkedSphere.exists_cap`: **the extension.**
-/

noncomputable section

open Set Topology Function Canon.Ends

namespace Canon.MarkedSphere

variable {E E' F F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']

/-- A cell has one boundary. -/
theorem rim_unique {n : ℕ} {B R R' : Set E} (h : IsPLCell n B R) (h' : IsPLCell n B R') :
    R = R' :=
  h.plBoundary_eq.symm.trans h'.plBoundary_eq

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- An interval times a cell is a cell. -/
theorem isPLCell_prod {n : ℕ} {A B : Set E} {C R : Set F} (hA : IsPLCell 0 A B)
    (hC : IsPLCell n C R) : IsPLCell (n + 1) (A ×ˢ C) (B ×ˢ C ∪ A ×ˢ R) := by
  obtain ⟨i, hi, rfl⟩ := hA
  obtain ⟨j, hj, rfl⟩ := hC
  let split : (Fin (n + 2) → ℝ) →ᴬ[ℝ] (Fin 1 → ℝ) × (Fin (n + 1) → ℝ) :=
    ((ContinuousLinearMap.pi fun _ : Fin 1 ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) ↦ ℝ) 0).prod
    (ContinuousLinearMap.pi fun k : Fin (n + 1) ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) ↦ ℝ) k.succ)).toContinuousAffineMap
  have hsplit : ∀ x, split x = (fun _ ↦ x 0, fun k ↦ x k.succ) := fun x ↦ rfl
  have hcons : ∀ (a : Fin 1 → ℝ) (y : Fin (n + 1) → ℝ),
      split (Fin.cons (a 0) y) = (a, y) := fun a y ↦ by
    rw [hsplit]
    exact Prod.ext (funext fun k ↦ by simp [Subsingleton.elim k 0]) (funext fun k ↦ by simp)
  have hbij : BijOn split (plBall (n + 2)) (plBall 1 ×ˢ plBall (n + 1)) := by
    refine ⟨fun x hx ↦ hsplit x ▸ ⟨fun _ ↦ hx 0, fun k ↦ hx k.succ⟩,
      fun x _ y _ he ↦ funext fun k ↦ ?_, fun z hz ↦ ⟨Fin.cons (z.1 0) z.2, fun k ↦ ?_, hcons _ _⟩⟩
    · rw [hsplit, hsplit, Prod.mk.injEq] at he
      refine Fin.cases ?_ (fun l ↦ ?_) k
      exacts [congrFun he.1 0, congrFun he.2 l]
    · refine Fin.cases ?_ (fun l ↦ ?_) k <;> simp [hz.1 0, hz.2 _]
  have hsph : split '' plSphere (n + 1) =
      plSphere 0 ×ˢ plBall (n + 1) ∪ plBall 1 ×ˢ plSphere n := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, ⟨hx, k, hk⟩, rfl⟩
      have h := hbij.mapsTo hx
      rw [hsplit] at h ⊢
      refine Fin.cases (motive := fun k ↦ |x k| = 1 → _) ?_ ?_ k hk
      · exact fun h0 ↦ .inl ⟨⟨h.1, 0, h0⟩, h.2⟩
      · exact fun l hl ↦ .inr ⟨h.1, h.2, l, hl⟩
    · rintro z hz
      have hz' : z ∈ plBall 1 ×ˢ plBall (n + 1) := by
        rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
        exacts [⟨h1.1, h2⟩, ⟨h1, h2.1⟩]
      obtain ⟨x, hx, rfl⟩ := hbij.surjOn hz'
      refine ⟨x, ⟨hx, ?_⟩, rfl⟩
      rw [hsplit] at hz
      rcases hz with ⟨⟨-, k, hk⟩, -⟩ | ⟨-, -, k, hk⟩
      exacts [⟨0, hk⟩, ⟨k.succ, hk⟩]
  refine ⟨Prod.map i j ∘ split,
    (isPiecewiseAffineBijOn_prodMap hi hj).comp (.of_affine split hbij), ?_⟩
  rw [image_comp, hsph, image_union, prodMap_image_prod, prodMap_image_prod, hi.bijOn.image_eq,
    hj.bijOn.image_eq]

omit [FiniteDimensional ℝ E] in
/-- A piece of a loop is a cell. -/
theorem isPLCell_arc {α : ℝ → E} {S : Set E} (hα : IsLoopParam α S) {a b : ℝ} (hab : a < b)
    (hsub : Icc a b ⊆ Icc 0 1) (hinj : InjOn α (Icc a b)) :
    IsPLCell 0 (α '' Icc a b) {α a, α b} := by
  let m : (Fin 1 → ℝ) →ᴬ[ℝ] ℝ := ((b - a) / 2) •
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ _ ((a + b) / 2)
  have hm : ∀ x, m x = (b - a) / 2 * x 0 + (a + b) / 2 := fun x ↦ by simp [m]
  have hbij : BijOn m (plBall 1) (Icc a b) := by
    refine ⟨fun x hx ↦ ?_, fun x _ y _ he ↦ funext fun k ↦ ?_, fun t ht ↦ ?_⟩
    · obtain ⟨h1, h2⟩ := abs_le.1 (hx 0)
      rw [hm]
      constructor <;> nlinarith
    · rw [hm, hm] at he
      rw [Subsingleton.elim k 0]
      nlinarith
    · refine ⟨fun _ ↦ (2 * t - a - b) / (b - a), fun _ ↦ ?_, ?_⟩
      · rw [abs_le, le_div_iff₀ (sub_pos.2 hab), div_le_iff₀ (sub_pos.2 hab)]
        constructor <;> linarith [ht.1, ht.2]
      · rw [hm]
        have := (sub_pos.2 hab).ne'
        field_simp
        ring
  have hαb : IsPiecewiseAffineBijOn α (Icc a b) (α '' Icc a b) :=
    ⟨hα.pl.mono hsub, hinj.bijOn_image⟩
  refine ⟨α ∘ m, hαb.comp (.of_affine m hbij), ?_⟩
  rw [image_comp, ← image_pair]
  refine congrArg (α '' ·) (Subset.antisymm ?_ ?_)
  · rintro _ ⟨x, ⟨-, k, hk⟩, rfl⟩
    obtain rfl : k = 0 := Fin.ext (by omega)
    rw [hm]
    rcases (abs_eq zero_le_one).1 hk with h | h <;> rw [h]
    · exact .inr (by show (b - a) / 2 * 1 + (a + b) / 2 = b; ring)
    · exact .inl (by ring)
  · rintro t (rfl | rfl)
    · exact ⟨fun _ ↦ -1, ⟨fun _ ↦ by simp, 0, by simp⟩, by rw [hm]; ring⟩
    · exact ⟨fun _ ↦ 1, ⟨fun _ ↦ by simp, 0, by simp⟩, by rw [hm]; ring⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- A point times a cell is a cell. -/
theorem isPLCell_singleton_prod {n : ℕ} {C R : Set F} (hC : IsPLCell n C R) (p : E) :
    IsPLCell n ({p} ×ˢ C) ({p} ×ˢ R) := by
  obtain ⟨j, hj, rfl⟩ := hC
  let a : F →ᴬ[ℝ] E × F := (ContinuousAffineMap.const ℝ F p).prod (ContinuousAffineMap.id ℝ F)
  have ha : ∀ q, a q = (p, q) := fun q ↦ rfl
  refine ⟨a ∘ j, (IsPiecewiseAffineBijOn.of_affine (s := C) (t := ({p} : Set E) ×ˢ C) a ⟨fun q hq ↦ ⟨rfl, hq⟩,
    fun q _ q' _ he ↦ (Prod.mk.inj he).2, ?_⟩).comp hj, ?_⟩
  · rintro ⟨_, q⟩ ⟨rfl, hq⟩
    exact ⟨q, hq, rfl⟩
  · rw [image_comp, singleton_prod]
    rfl

omit [FiniteDimensional ℝ E] in
/-- The two arcs of a divided loop meet in their ends. -/
theorem IsLoopParam.halves {γ : ℝ → E} {S : Set E} (hγ : IsLoopParam γ S) {t₁ : ℝ}
    (ht₁ : t₁ ∈ Ioo (0 : ℝ) 1) :
    InjOn γ (Icc 0 t₁) ∧ InjOn γ (Icc t₁ 1) ∧ γ 0 ≠ γ t₁ ∧
      γ '' Icc 0 t₁ ∩ γ '' Icc t₁ 1 = {γ 0, γ t₁} := by
  have h2 : InjOn γ (Icc t₁ 1) := by
    intro x hx y hy he
    rcases hx.2.lt_or_eq with hx1 | rfl <;> rcases hy.2.lt_or_eq with hy1 | rfl
    · exact hγ.injOn ⟨ht₁.1.le.trans hx.1, hx1⟩ ⟨ht₁.1.le.trans hy.1, hy1⟩ he
    · linarith [hγ.injOn ⟨ht₁.1.le.trans hx.1, hx1⟩ ⟨le_rfl, one_pos⟩
        (he.trans hγ.closed.symm), hx.1, ht₁.1]
    · linarith [hγ.injOn ⟨le_rfl, one_pos⟩ ⟨ht₁.1.le.trans hy.1, hy1⟩ (hγ.closed.trans he),
        hy.1, ht₁.1]
    · rfl
  refine ⟨hγ.injOn.mono (Icc_subset_Ico_right ht₁.2), h2, fun he ↦
    ht₁.1.ne (hγ.injOn ⟨le_rfl, one_pos⟩ ⟨ht₁.1.le, ht₁.2⟩ he), Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨⟨s, hs, rfl⟩, ⟨s', hs', he⟩⟩
    rcases hs'.2.lt_or_eq with h1 | rfl
    · obtain rfl : s' = s := hγ.injOn ⟨ht₁.1.le.trans hs'.1, h1⟩
        ⟨hs.1, hs.2.trans_lt ht₁.2⟩ he
      exact .inr (congrArg γ (le_antisymm hs.2 hs'.1))
    · exact .inl (he.symm.trans hγ.closed.symm)
  · rintro _ (rfl | rfl)
    exacts [⟨⟨0, left_mem_Icc.2 ht₁.1.le, rfl⟩, ⟨1, right_mem_Icc.2 ht₁.2.le, hγ.closed.symm⟩⟩,
      ⟨⟨t₁, right_mem_Icc.2 ht₁.1.le, rfl⟩, ⟨t₁, left_mem_Icc.2 ht₁.2.le, rfl⟩⟩]

omit [FiniteDimensional ℝ E] in
/-- A circle covered by two closed sets with two common points is parametrised from one of them,
each set being run through in one stretch. -/
theorem exists_loop_division {γ : ℝ → E} {S : Set E} (hγ : IsLoopParam γ S) {A B : Set E}
    (hA : IsClosed A) (hB : IsClosed B) (hu : A ∪ B = S) {p q : E} (hpq : p ≠ q)
    (hi : A ∩ B = {p, q}) (hAB : ¬A ⊆ B) (hBA : ¬B ⊆ A) :
    ∃ (α : ℝ → E) (t₁ : ℝ), IsLoopParam α S ∧ t₁ ∈ Ioo (0 : ℝ) 1 ∧ α 0 = p ∧
      (α '' Icc 0 t₁ = A ∧ α '' Icc t₁ 1 = B ∨ α '' Icc 0 t₁ = B ∧ α '' Icc t₁ 1 = A) := by
  have hpS : p ∈ S ∧ q ∈ S :=
    ⟨hu.subset (.inl (hi.ge (.inl rfl)).1), hu.subset (.inl (hi.ge (.inr rfl)).1)⟩
  obtain ⟨s₀, hs₀, hp⟩ := hγ.image.ge hpS.1
  set α := fun t ↦ loopCover γ (t + s₀)
  have hα : IsLoopParam α S := hγ.rotate s₀
  have hα0 : α 0 = p := by simp only [α, zero_add, hγ.loopCover_eq hs₀, hp]
  obtain ⟨t₁, ht, hq⟩ := hα.image.ge hpS.2
  have ht₁ : t₁ ∈ Ioo (0 : ℝ) 1 :=
    ⟨ht.1.lt_of_ne fun h ↦ hpq (by rw [← hα0, h, hq]),
      ht.2.lt_of_ne fun h ↦ hpq (by rw [← hα0, hα.closed, ← h, hq])⟩
  have hstretch : ∀ a b : ℝ, a < b → Icc a b ⊆ Icc 0 1 → t₁ ∉ Ioo a b →
      α a ∈ A ∩ B → α b ∈ A ∩ B → α '' Icc a b ⊆ A ∨ α '' Icc a b ⊆ B := by
    intro a b hab hsub hmid ha hb
    have hpre : IsPreconnected (α '' Ioo a b) :=
      isPreconnected_Ioo.image α (hα.pl.1.mono (Ioo_subset_Icc_self.trans hsub))
    have hno : α '' Ioo a b ∩ (A ∩ B) = ∅ := by
      rw [hi, eq_empty_iff_forall_notMem]
      rintro _ ⟨⟨t, ht', rfl⟩, h⟩
      have htI := hsub (Ioo_subset_Icc_self ht')
      have ht1 : t < 1 := ht'.2.trans_le (hsub (right_mem_Icc.2 hab.le)).2
      have ht0 : 0 < t := (hsub (left_mem_Icc.2 hab.le)).1.trans_lt ht'.1
      rcases h with h | h
      · exact ht0.ne (hα.injOn ⟨le_rfl, one_pos⟩ ⟨htI.1, ht1⟩ (hα0.trans h.symm))
      · exact hmid (hα.injOn ⟨ht₁.1.le, ht₁.2⟩ ⟨htI.1, ht1⟩ (hq.trans h.symm) ▸ ht')
    have hsub' : α '' Ioo a b ⊆ A ∪ B :=
      hu.symm ▸ hα.image ▸ image_mono (Ioo_subset_Icc_self.trans hsub)
    have key : ∀ C, α '' Ioo a b ⊆ C → α a ∈ C → α b ∈ C → α '' Icc a b ⊆ C := by
      rintro C hC haC hbC _ ⟨t, ht', rfl⟩
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht' with rfl | rfl | h
      exacts [haC, hbC, hC (mem_image_of_mem α h)]
    by_cases h : α '' Ioo a b ⊆ A
    · exact .inl (key A h ha.1 hb.1)
    · refine .inr (key B (fun y hy ↦ ?_) ha.2 hb.2)
      obtain ⟨z, hz, hzA⟩ := not_subset.1 h
      by_contra hyB
      obtain ⟨w, hw⟩ := isPreconnected_closed_iff.1 hpre A B hA hB hsub'
        ⟨y, hy, (hsub' hy).resolve_right hyB⟩ ⟨z, hz, (hsub' hz).resolve_left hzA⟩
      exact (hno ▸ hw : w ∈ (∅ : Set E))
  have hmem : ∀ t ∈ ({0, t₁, 1} : Set ℝ), α t ∈ A ∩ B := by
    rw [hi]
    rintro t (rfl | rfl | rfl)
    exacts [.inl hα0, .inr hq, .inl (hα.closed.symm.trans hα0)]
  have hcov : α '' Icc 0 t₁ ∪ α '' Icc t₁ 1 = A ∪ B := by
    rw [hu, ← image_union, Icc_union_Icc_eq_Icc ht₁.1.le ht₁.2.le, hα.image]
  obtain ⟨-, -, -, hmeet⟩ := hα.halves ht₁
  rw [hα0, hq] at hmeet
  have hfull : ∀ {P Q U V : Set E}, P ∪ Q = U ∪ V → P ⊆ U → Q ⊆ V → U ∩ V ⊆ P → U ⊆ P :=
    fun hPQ _ hQ hUV x hx ↦ (hPQ.ge (.inl hx)).elim id fun h ↦ hUV ⟨hx, hQ h⟩
  have hmeet' : A ∩ B ⊆ α '' Icc 0 t₁ ∧ A ∩ B ⊆ α '' Icc t₁ 1 :=
    ⟨hi.trans hmeet.symm ▸ inter_subset_left, hi.trans hmeet.symm ▸ inter_subset_right⟩
  refine ⟨α, t₁, hα, ht₁, hα0, ?_⟩
  rcases hstretch 0 t₁ ht₁.1 (Icc_subset_Icc_right ht₁.2.le) (fun h ↦ h.2.false)
      (hmem 0 (by simp)) (hmem t₁ (by simp)) with h₁ | h₁ <;>
    rcases hstretch t₁ 1 ht₁.2 (Icc_subset_Icc_left ht₁.1.le) (fun h ↦ h.1.false)
      (hmem t₁ (by simp)) (hmem 1 (by simp)) with h₂ | h₂
  · exact absurd ((subset_union_right.trans hcov.ge).trans (union_subset h₁ h₂)) hBA
  · exact .inl ⟨h₁.antisymm (hfull hcov h₁ h₂ hmeet'.1),
      h₂.antisymm (hfull (by rwa [union_comm, union_comm B]) h₂ h₁ (inter_comm A B ▸ hmeet'.2))⟩
  · exact .inr ⟨h₁.antisymm (hfull (by rwa [union_comm B]) h₁ h₂ (inter_comm A B ▸ hmeet'.1)),
      h₂.antisymm (hfull (by rwa [union_comm]) h₂ h₁ hmeet'.2)⟩
  · exact absurd ((subset_union_left.trans hcov.ge).trans (union_subset h₁ h₂)) hAB

section Torus

variable {A RA : Set E} {A' RA' : Set E'} {D RB : Set F} {D' RB' : Set F'} {α : ℝ → E}
  {α' : ℝ → E'} {t₁ : ℝ} {h : E × F → E' × F'}
  (hD : IsPLCell 1 D RB) (hD' : IsPLCell 1 D' RB') (hα : IsLoopParam α RA)
  (hα' : IsLoopParam α' RA') (ht₁ : t₁ ∈ Ioo (0 : ℝ) 1)
  (hh : IsPiecewiseAffineBijOn h (RA ×ˢ D) (RA' ×ˢ D'))
  (hmer : h '' ({α 0} ×ˢ D) = {α' 0} ×ˢ D')
  (harc₁ : h '' ((α '' Icc 0 t₁) ×ˢ D) = (α' '' Icc 0 t₁) ×ˢ D')
  (harc₂ : h '' ((α '' Icc t₁ 1) ×ˢ D) = (α' '' Icc t₁ 1) ×ˢ D')

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
include hD hD' hα hα' ht₁ hh hmer harc₁ harc₂ in
/-- **The torus.**  The bijection carries the meridians and the two pieces of the torus onto
their counterparts. -/
theorem image_torus :
    h '' ({α 0} ×ˢ RB) = {α' 0} ×ˢ RB' ∧
      h '' ((α '' Icc 0 t₁) ×ˢ RB) = (α' '' Icc 0 t₁) ×ˢ RB' ∧
      h '' ((α '' Icc t₁ 1) ×ˢ RB) = (α' '' Icc t₁ 1) ×ˢ RB' := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have ht : t₁ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht₁
  obtain ⟨hi₁, hi₂, hne, hint⟩ := hα.halves ht₁
  obtain ⟨hi₁', hi₂', hne', hint'⟩ := hα'.halves ht₁
  have hsub : ∀ t ∈ Icc (0 : ℝ) 1, ({α t} : Set E) ×ˢ D ⊆ RA ×ˢ D := fun t ht ↦
    prod_mono (singleton_subset_iff.2 (hα.image ▸ mem_image_of_mem α ht)) subset_rfl
  have harc : ∀ {a b : ℝ}, Icc a b ⊆ Icc 0 1 → (α '' Icc a b) ×ˢ D ⊆ RA ×ˢ D := fun hab ↦
    prod_mono ((image_mono hab).trans hα.image.subset) subset_rfl
  have hI₁ : Icc (0 : ℝ) t₁ ⊆ Icc 0 1 := Icc_subset_Icc_right ht₁.2.le
  have hI₂ : Icc t₁ (1 : ℝ) ⊆ Icc 0 1 := Icc_subset_Icc_left ht₁.1.le
  -- both meridian discs
  have hmid : h '' ({α t₁} ×ˢ D) = {α' t₁} ×ˢ D' := by
    have hpair : h '' (({α 0, α t₁} : Set E) ×ˢ D) = ({α' 0, α' t₁} : Set E') ×ˢ D' := by
      rw [← hint, ← hint', inter_prod, inter_prod, hh.bijOn.injOn.image_inter (harc hI₁)
        (harc hI₂), harc₁, harc₂]
    have hd : (({α 0, α t₁} : Set E) ×ˢ D) \ ({α 0} ×ˢ D) = {α t₁} ×ˢ D := by
      rw [prod_sdiff_prod, sdiff_self, prod_empty, empty_union, insert_sdiff_of_mem _ (mem_singleton _),
        sdiff_singleton_eq_self (by simpa using hne)]
    have hd' : (({α' 0, α' t₁} : Set E') ×ˢ D') \ ({α' 0} ×ˢ D') = {α' t₁} ×ˢ D' := by
      rw [prod_sdiff_prod, sdiff_self, prod_empty, empty_union, insert_sdiff_of_mem _ (mem_singleton _),
        sdiff_singleton_eq_self (by simpa using hne')]
    rw [← hd, ← hd', (hh.bijOn.injOn.mono (prod_mono (insert_subset
      (hα.image ▸ mem_image_of_mem α h01) (singleton_subset_iff.2
        (hα.image ▸ mem_image_of_mem α ht))) subset_rfl)).image_sdiff_subset
      (prod_mono (singleton_subset_iff.2 (mem_insert _ _)) subset_rfl), hpair, hmer]
  -- their rims
  have hrim : ∀ t ∈ Icc (0 : ℝ) 1, h '' ({α t} ×ˢ D) = {α' t} ×ˢ D' →
      h '' ({α t} ×ˢ RB) = {α' t} ×ˢ RB' := fun t ht he ↦
    rim_unique ((isPLCell_singleton_prod hD (α t)).image (f := h)
      ⟨hh.isPiecewiseAffineOn.mono (hsub t ht), he ▸ (hh.bijOn.injOn.mono (hsub t ht)).bijOn_image⟩)
      (isPLCell_singleton_prod hD' (α' t))
  -- an arc times the disc is a cell
  have hpiece : ∀ {a b : ℝ}, a < b → Icc a b ⊆ Icc 0 1 → InjOn α (Icc a b) →
      InjOn α' (Icc a b) → h '' ((α '' Icc a b) ×ˢ D) = (α' '' Icc a b) ×ˢ D' →
      h '' ({α a} ×ˢ D) = {α' a} ×ˢ D' → h '' ({α b} ×ˢ D) = {α' b} ×ˢ D' →
      h '' ((α '' Icc a b) ×ˢ RB) = (α' '' Icc a b) ×ˢ RB' := by
    intro a b hab hI hj hj' he hea heb
    have ha := hI (left_mem_Icc.2 hab.le)
    have hb := hI (right_mem_Icc.2 hab.le)
    have hP : ({α a, α b} : Set E) ×ˢ D ⊆ (α '' Icc a b) ×ˢ D :=
      prod_mono (insert_subset (mem_image_of_mem α (left_mem_Icc.2 hab.le))
        (singleton_subset_iff.2 (mem_image_of_mem α (right_mem_Icc.2 hab.le)))) subset_rfl
    have hA : (α '' Icc a b) ×ˢ RB ⊆ (α '' Icc a b) ×ˢ D := prod_mono subset_rfl hD.subset
    have hR := rim_unique ((isPLCell_prod (isPLCell_arc hα hab hI hj) hD).image (f := h)
      ⟨hh.isPiecewiseAffineOn.mono (harc hI), he ▸ (hh.bijOn.injOn.mono (harc hI)).bijOn_image⟩)
      (isPLCell_prod (isPLCell_arc hα' hab hI hj') hD')
    have hends : h '' (({α a, α b} : Set E) ×ˢ D) = ({α' a, α' b} : Set E') ×ˢ D' := by
      rw [← singleton_union, ← singleton_union, union_prod, union_prod, image_union, hea, heb]
    have hendsR : h '' (({α a, α b} : Set E) ×ˢ RB) = ({α' a, α' b} : Set E') ×ˢ RB' := by
      rw [← singleton_union, ← singleton_union, union_prod, union_prod, image_union,
        hrim a ha hea, hrim b hb heb]
    rw [image_union, hends] at hR
    refine Subset.antisymm ?_ ?_
    · rintro y hy
      have hy' : y ∈ ({α' a, α' b} : Set E') ×ˢ D' ∪ (α' '' Icc a b) ×ˢ RB' := hR ▸ .inr hy
      rcases hy' with hy' | hy'
      · obtain ⟨x, hx, rfl⟩ := hy
        obtain ⟨z, hz, hzx⟩ := hends.ge hy'
        obtain rfl := hh.bijOn.injOn (harc hI (hP hz)) (harc hI (hA hx)) hzx
        have := hendsR.le (mem_image_of_mem h (⟨hz.1, hx.2⟩ : z ∈ ({α a, α b} : Set E) ×ˢ RB))
        refine ⟨?_, this.2⟩
        rcases this.1 with e | e <;> rw [e]
        exacts [mem_image_of_mem α' (left_mem_Icc.2 hab.le),
          mem_image_of_mem α' (right_mem_Icc.2 hab.le)]
      · exact hy'
    · rintro y hy
      rcases hR.ge (.inr hy) with hy' | hy'
      · obtain ⟨x, hx, rfl⟩ := hendsR.ge (⟨hy'.1, hy.2⟩ : y ∈ ({α' a, α' b} : Set E') ×ˢ RB')
        refine mem_image_of_mem h ⟨?_, hx.2⟩
        rcases hx.1 with e | e <;> rw [e]
        exacts [mem_image_of_mem α (left_mem_Icc.2 hab.le),
          mem_image_of_mem α (right_mem_Icc.2 hab.le)]
      · exact hy'
  exact ⟨hrim 0 h01 hmer, hpiece ht₁.1 hI₁ hi₁ hi₁' harc₁ hmer hmid,
    hpiece ht₁.2 hI₂ hi₂ hi₂' harc₂ hmid (by rw [← hα.closed, ← hα'.closed]; exact hmer)⟩

omit [FiniteDimensional ℝ F] in
include hD hD' hα hα' ht₁ hh hmer harc₁ harc₂ in
/-- **Capping.**  If the second coordinate of the image of a longitude has a lift, then the
bijection extends to the boundaries of the products. -/
theorem exists_cap (hA : IsPLCell 1 A RA) (hA' : IsPLCell 1 A' RA') {β' : ℝ → F'}
    (hβ' : IsLoopParam β' RB') {b : F} (hb : b ∈ RB) {g : E → ℝ} (hg : ContinuousOn g RA)
    (hgl : ∀ a ∈ RA, loopCover β' (g a) = (h (a, b)).2) :
    ∃ G, IsPiecewiseAffineBijOn G (RA ×ˢ D ∪ A ×ˢ RB) (RA' ×ˢ D' ∪ A' ×ˢ RB') ∧
      EqOn G h (RA ×ˢ D) := by
  obtain ⟨hm, h₁, h₂⟩ := image_torus hD hD' hα hα' ht₁ hh hmer harc₁ harc₂
  obtain ⟨β₀, hβ₀⟩ := exists_loopParam_of_cell hD
  obtain ⟨s₀, hs₀, rfl⟩ := hβ₀.image.ge hb
  have hβ : IsLoopParam (fun s ↦ loopCover β₀ (s + s₀)) RB := hβ₀.rotate s₀
  have hcov : Icc (0 : ℝ) t₁ ∪ Icc t₁ 1 = Icc 0 1 := Icc_union_Icc_eq_Icc ht₁.1.le ht₁.2.le
  have hsub : RA ×ˢ RB ⊆ RA ×ˢ D := prod_mono subset_rfl hD.subset
  have htor : IsPiecewiseAffineBijOn h (RA ×ˢ RB) (RA' ×ˢ RB') := by
    refine ⟨hh.isPiecewiseAffineOn.mono hsub, ?_⟩
    have he : h '' (RA ×ˢ RB) = RA' ×ˢ RB' := by
      rw [← hα.image, ← hα'.image, ← hcov, image_union, image_union, union_prod, union_prod,
        image_union, h₁, h₂]
    exact he ▸ (hh.bijOn.injOn.mono hsub).bijOn_image
  obtain ⟨G₁, hG₁, hG₁h⟩ := exists_solidTorus_extension hA hA' hα hα' hβ hβ' ht₁ htor hm
    (mapsTo_iff_image_subset.2 h₁.subset) (mapsTo_iff_image_subset.2 h₂.subset)
    (f := g ∘ α) (hg.comp hα.pl.1 fun t ht ↦ hα.image ▸ mem_image_of_mem α ht)
    (fun t ht ↦ by
      rw [comp_apply, hgl _ (hα.image ▸ mem_image_of_mem α ht)]
      simp only [zero_add, hβ₀.loopCover_eq hs₀])
    (congrArg g hα.closed)
  have hint : RA ×ˢ D ∩ A ×ˢ RB = RA ×ˢ RB := by
    rw [prod_inter_prod, inter_eq_left.2 hA.subset, inter_eq_right.2 hD.subset]
  have hint' : RA' ×ˢ D' ∩ A' ×ˢ RB' = RA' ×ˢ RB' := by
    rw [prod_inter_prod, inter_eq_left.2 hA'.subset, inter_eq_right.2 hD'.subset]
  obtain ⟨G, hG, hGh, -⟩ := IsPiecewiseAffineBijOn.exists_union
    (hA.isCompact_boundary.isClosed.prod hD.isCompact.isClosed)
    (hA.isCompact.isClosed.prod hD.isCompact_boundary.isClosed) hh hG₁
    (by rw [hint]; exact hG₁h.symm) (by rw [hint, hint']; exact htor.bijOn.image_eq.superset)
  exact ⟨G, hG, hGh⟩

end Torus

end Canon.MarkedSphere
