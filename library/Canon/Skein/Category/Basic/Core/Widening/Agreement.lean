import Canon.Skein.Category.Basic.Core
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Homeomorph.Lemmas

open unitInterval

namespace RibbonGraph

/-- Characterisation (Cooke, Definition 1.1): a ribbon graph of `Canon.Skein.Category.Basic.Core`
with no coupons and no annuli is, as a space, the disjoint union of its ribbons `I × I`, by the
map that sends the point with parameter `(r, t, s)` to `(r, t, s)`.
Catalogue: qt-def-ribbon-graph-ribbons-and-coupons. -/
theorem exists_homeomorph_squares (G : RibbonGraph) (hc : G.coupons = 0)
    (ha : ∀ r, G.closed r = false) :
    ∃ h : G.space ≃ₜ Fin G.ribbons × I × I, ∀ p, h (G.pt (.inl p)) = p := by
  have hE : ∀ q : Fin G.coupons × I × I, False := fun q => (Fin.cast hc q.1).elim0
  let f : (Fin G.ribbons × I × I) ⊕ (Fin G.coupons × I × I) → Fin G.ribbons × I × I :=
    Sum.elim id fun q => (hE q).elim
  have hf : Continuous f := by
    refine continuous_sum_dom.2 ⟨continuous_id, ?_⟩
    refine continuous_def.2 fun s _ => ?_
    convert isOpen_empty
    ext q
    exact (hE q).elim
  have hg : ∀ a a', G.Glue a a' → f a = f a' := by
    intro a a' h
    cases h with
    | annulus r s hr => exact absurd hr (by simp [ha r])
    | coupon c b k s => exact (Fin.cast hc c).elim0
  refine ⟨{ toFun := Quot.lift f hg
            invFun := fun p => G.pt (.inl p)
            left_inv := ?_
            right_inv := fun p => rfl
            continuous_toFun := continuous_quot_lift _ hf
            continuous_invFun := continuous_quot_mk.comp continuous_inl }, fun p => rfl⟩
  refine Quot.ind fun a => ?_
  rcases a with p | q
  · rfl
  · exact (hE q).elim

/-- Characterisation (Cooke, Definition 1.1): a ribbon graph of `Canon.Skein.Category.Basic.Core`
with no coupons whose ribbons are all closed is, as a space, a disjoint union of annuli `S¹ × I`,
by the map that sends the point with parameter `(r, t, s)` to `(r, t mod 1, s)`; one closed
ribbon gives one annulus.
Catalogue: qt-def-ribbon-graph-ribbons-and-coupons. -/
theorem exists_homeomorph_annuli (G : RibbonGraph) (hc : G.coupons = 0)
    (ha : ∀ r, G.closed r = true) :
    ∃ h : G.space ≃ₜ Fin G.ribbons × AddCircle (1 : ℝ) × I,
      ∀ r t s, h (G.pt (.inl (r, t, s))) = (r, ((t : ℝ) : AddCircle (1 : ℝ)), s) := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have hE : ∀ q : Fin G.coupons × I × I, False := fun q => (Fin.cast hc q.1).elim0
  let f : (Fin G.ribbons × I × I) ⊕ (Fin G.coupons × I × I) →
      Fin G.ribbons × AddCircle (1 : ℝ) × I :=
    Sum.elim (fun p => (p.1, ((p.2.1 : ℝ) : AddCircle (1 : ℝ)), p.2.2)) fun q => (hE q).elim
  have hf : Continuous f := by
    refine continuous_sum_dom.2 ⟨?_, ?_⟩
    · exact continuous_fst.prodMk (((AddCircle.continuous_mk' 1).comp
        (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).prodMk
          (continuous_snd.comp continuous_snd))
    · refine continuous_def.2 fun s _ => ?_
      convert isOpen_empty
      ext q
      exact (hE q).elim
  have hg : ∀ a a', G.Glue a a' → f a = f a' := by
    intro a a' h
    cases h with
    | annulus r s hr =>
      simp only [f, Sum.elim_inl, Set.Icc.coe_zero, Set.Icc.coe_one, AddCircle.coe_zero,
        AddCircle.coe_period]
    | coupon c b k s => exact (Fin.cast hc c).elim0
  have key : ∀ x : G.space, ∃ (r : Fin G.ribbons) (t s : I), (t : ℝ) < 1 ∧
      x = G.pt (.inl (r, t, s)) := by
    refine Quot.ind fun a => ?_
    rcases a with ⟨r, t, s⟩ | q
    · rcases lt_or_eq_of_le t.2.2 with ht | ht
      · exact ⟨r, t, s, ht, rfl⟩
      · refine ⟨r, 0, s, by norm_num, ?_⟩
        have : t = 1 := Subtype.ext ht
        subst this
        exact (Quot.sound (RibbonGraph.Glue.annulus r s (ha r))).symm
    · exact (hE q).elim
  have hinj : Function.Injective (Quot.lift f hg) := by
    intro x y hxy
    obtain ⟨r, t, s, ht, rfl⟩ := key x
    obtain ⟨r', t', s', ht', rfl⟩ := key y
    change (r, ((t : ℝ) : AddCircle (1 : ℝ)), s) = (r', ((t' : ℝ) : AddCircle (1 : ℝ)), s')
      at hxy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨rfl, h2, rfl⟩ := hxy
    rw [AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) ⟨t.2.1, by simpa using ht⟩
      ⟨t'.2.1, by simpa using ht'⟩] at h2
    have : t = t' := Subtype.ext h2
    subst this
    rfl
  have hsurj : Function.Surjective (Quot.lift f hg) := by
    rintro ⟨r, z, s⟩
    let y := AddCircle.equivIco 1 0 z
    have hy : (y : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨y.2.1, le_of_lt (by simpa using y.2.2)⟩
    refine ⟨G.pt (.inl (r, ⟨y, hy⟩, s)), ?_⟩
    change (r, ((y : ℝ) : AddCircle (1 : ℝ)), s) = (r, z, s)
    rw [AddCircle.coe_equivIco]
  have hcont : Continuous (Equiv.ofBijective _ ⟨hinj, hsurj⟩) := continuous_quot_lift _ hf
  have : CompactSpace G.space := inferInstanceAs (CompactSpace (Quot _))
  exact ⟨hcont.homeoOfEquivCompactToT2, fun r t s => rfl⟩

/-- The gluing rule of `RibbonGraph.Glue` is a choice of parameters: it glues an attached base
along the coupon slot exactly when the strand points up there, and reversed otherwise.
Over the pieces, the space of a ribbon graph of `Canon.Skein.Category.Basic.Core` is
homeomorphic to the quotient by the other rule, which reverses the attached base `(r, e)` of a
ribbon exactly when `e = b` for the coupon base `b` that it meets, by the map `s ↦ 1 − s` on the down ribbons and
the identity on the up ribbons and on the coupons; annuli are glued as before.
Catalogue: qt-def-ribbon-graph-ribbons-and-coupons. -/
theorem exists_homeomorph_glue_flip_end (G : RibbonGraph) :
    ∃ h : G.space ≃ₜ Quot (fun a a' : (Fin G.ribbons × I × I) ⊕ (Fin G.coupons × I × I) =>
        (∃ (r : Fin G.ribbons) (s : I), G.closed r = true ∧ a = .inl (r, 0, s) ∧
          a' = .inl (r, 1, s)) ∨
        ∃ (c : Fin G.coupons) (b : Bool) (k : Fin (G.arity c b)) (s : I),
          a = .inl ((G.slot ⟨c, b, k⟩).1, if (G.slot ⟨c, b, k⟩).2 then 1 else 0, s) ∧
          a' = .inr (c, slotPos _ k (if (G.slot ⟨c, b, k⟩).2 = b then unitInterval.symm s else s),
            if b then 1 else 0)),
      (∀ r t s, h (G.pt (.inl (r, t, s))) =
        Quot.mk _ (.inl (r, t, if G.up r then s else unitInterval.symm s))) ∧
      ∀ q, h (G.pt (.inr q)) = Quot.mk _ (.inr q) := by
  let φ : (Fin G.ribbons × I × I) ⊕ (Fin G.coupons × I × I) →
      (Fin G.ribbons × I × I) ⊕ (Fin G.coupons × I × I) :=
    Sum.map (fun p => (p.1, p.2.1, if G.up p.1 then p.2.2 else unitInterval.symm p.2.2)) id
  have hφφ : ∀ p, φ (φ p) = p := by
    rintro (⟨r, t, s⟩ | q)
    · cases hu : G.up r <;> simp [φ, hu, unitInterval.symm_symm]
    · rfl
  have hφ : Continuous φ := by
    refine Continuous.sumMap (continuous_prod_of_discrete_left.2 fun r => ?_) continuous_id
    cases hu : G.up r
    · simp only [hu, Bool.false_eq_true, ↓reduceIte]
      exact continuous_const.prodMk
        (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd))
    · simp only [hu, ↓reduceIte]
      exact continuous_const.prodMk (continuous_fst.prodMk continuous_snd)
  have hsl : ∀ (c : Fin G.coupons) (b : Bool) (k : Fin (G.arity c b)) (s : I),
      slotPos _ k (if (G.slot ⟨c, b, k⟩).2 = b then unitInterval.symm
        (if G.up (G.slot ⟨c, b, k⟩).1 then s else unitInterval.symm s)
        else (if G.up (G.slot ⟨c, b, k⟩).1 then s else unitInterval.symm s)) =
      slotPos _ k (if ((G.up (G.slot ⟨c, b, k⟩).1 == (G.slot ⟨c, b, k⟩).2) ^^ b)
        then s else unitInterval.symm s) := by
    intro c b k s
    generalize G.slot ⟨c, b, k⟩ = q
    obtain ⟨r, e⟩ := q
    cases e <;> cases b <;> cases hu : G.up r <;>
      simp [unitInterval.symm_symm]
  have hsl' : ∀ (c : Fin G.coupons) (b : Bool) (k : Fin (G.arity c b)) (s : I),
      slotPos _ k (if ((G.up (G.slot ⟨c, b, k⟩).1 == (G.slot ⟨c, b, k⟩).2) ^^ b) then
        (if G.up (G.slot ⟨c, b, k⟩).1 then s else unitInterval.symm s)
        else unitInterval.symm (if G.up (G.slot ⟨c, b, k⟩).1 then s else unitInterval.symm s)) =
      slotPos _ k (if (G.slot ⟨c, b, k⟩).2 = b then unitInterval.symm s else s) := by
    intro c b k s
    generalize G.slot ⟨c, b, k⟩ = q
    obtain ⟨r, e⟩ := q
    cases e <;> cases b <;> cases hu : G.up r <;>
      simp [unitInterval.symm_symm]
  refine ⟨{ toFun := Quot.lift (fun p => Quot.mk _ (φ p)) ?_
            invFun := Quot.lift (fun p => G.pt (φ p)) ?_
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp hφ)
            continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp hφ) },
    fun r t s => rfl, fun q => rfl⟩
  · intro a a' h
    cases h with
    | annulus r s hr =>
      exact Quot.sound (Or.inl ⟨r, if G.up r then s else unitInterval.symm s, hr, rfl, rfl⟩)
    | coupon c b k s =>
      refine Quot.sound (Or.inr ⟨c, b, k, if G.up (G.slot ⟨c, b, k⟩).1 then s
        else unitInterval.symm s, rfl, ?_⟩)
      simp only [φ, Sum.map_inr, id]
      rw [hsl]
  · intro a a' h
    rcases h with ⟨r, s, hr, rfl, rfl⟩ | ⟨c, b, k, s, rfl, rfl⟩
    · exact Quot.sound (RibbonGraph.Glue.annulus r _ hr)
    · have e := Quot.sound (RibbonGraph.Glue.coupon c b k
        (if G.up (G.slot ⟨c, b, k⟩).1 then s else unitInterval.symm s))
      rw [hsl'] at e
      exact e
  · refine Quot.ind fun p => ?_
    exact congrArg (Quot.mk _) (hφφ p)
  · refine Quot.ind fun p => ?_
    exact congrArg (Quot.mk _) (hφφ p)

end RibbonGraph
