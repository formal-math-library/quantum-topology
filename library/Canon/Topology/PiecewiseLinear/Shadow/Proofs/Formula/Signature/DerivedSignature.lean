/-
The orientation and the signature of a derived subdivision.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.Cochain.Invariance
import Canon.Lemmas.Topology.PiecewiseLinear.Cochain.SignatureTransfer
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Signature.Flags

/-!
# Derived subdivisions of oriented complexes

A flag carries the sign of its listing.  A map sending each centre to a vertex of its face covers
each simplex once and approximates the identity, so the signature is that of the old complex.

## Main results

* `ShadowSignature.derivedOrientation`: the orientation.
* `ShadowSignature.signature_derivedOrientation`: the signature is kept.
-/

noncomputable section

open Finset Geometry Geometry.SimplicialComplex Canon Canon.Ends SimplicialCochain

namespace ShadowSignature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {c : Finset E → E}

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
/-- Listings whose first initial parts agree have equal first entries. -/
theorem eq_of_image_Iic_eq {n : ℕ} {x y : Fin (n + 1) → E} (hx : Function.Injective x)
    (i : Fin (n + 1)) (h : ∀ k ≤ i, (Iic k).image x = (Iic k).image y) : x i = y i := by
  induction i using WellFoundedLT.induction with | _ i ih => ?_
  obtain ⟨j, hj, hjx⟩ := mem_image.1
    (h i le_rfl ▸ mem_image_of_mem x (mem_Iic.2 le_rfl) : x i ∈ (Iic i).image y)
  rcases (mem_Iic.1 hj).eq_or_lt with rfl | hlt
  · exact hjx.symm
  · exact absurd (hx ((ih j hlt fun k hk => h k (hk.trans hlt.le)).trans hjx)) hlt.ne

/-- An order of five letters that keeps all initial parts but one is the order itself or odd. -/
theorem sign_eq_neg_one_of_image_Iic : ∀ (ρ : Equiv.Perm (Fin 5)) (j : Fin 5),
    (∀ i, i ≠ j → (Iic i).image ρ = Iic i) → ρ = 1 ∨ Equiv.Perm.sign ρ = -1 := by
  decide +kernel

variable (hc : IsCentreMap K c) (hdim : ∀ s ∈ K.faces, s.card ≤ 5)
include hdim

theorem exists_flag_perm {v : Fin 5 → E} (hv : (derived K c hc).IsOrderedFace v) :
    ∃ (x : Fin 5 → E) (π : Equiv.Perm (Fin 5)), K.IsOrderedFace x ∧ flag c x ∘ π = v := by
  have hb : Function.Bijective (centreColour K c ∘ v) := Finite.injective_iff_bijective.1
    fun i j h => hv.1 (injOn_centreColour hdim hv.2 (by simp) (by simp) h)
  obtain ⟨x, hx, hxv⟩ := exists_flag_eq hdim (v := v ∘ (Equiv.ofBijective _ hb).symm)
    ((isOrderedFace_comp_perm v _).2 hv)
    (funext fun i => (Equiv.ofBijective _ hb).apply_symm_apply i)
  exact ⟨x, Equiv.ofBijective _ hb, hx, by
    rw [hxv, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]⟩

omit hdim in
theorem eq_of_flag_perm_eq (hc : IsCentreMap K c) {x y : Fin 5 → E} {π ρ : Equiv.Perm (Fin 5)}
    (hx : K.IsOrderedFace x) (hy : K.IsOrderedFace y) (h : flag c x ∘ π = flag c y ∘ ρ) :
    π = ρ ∧ x = y := by
  have hp : π = ρ := Equiv.ext fun i => by
    rw [← centreColour_flag hc hx (π i), ← centreColour_flag hc hy (ρ i)]
    exact congrArg _ (congrFun h i)
  subst hp
  exact ⟨rfl, flag_injective hc hx hy (π.surjective.injective_comp_right h)⟩

open Classical in
/-- The sign of a reordered flag. -/
def derivedSign (ω : K.Orientation 4) (v : Fin 5 → E) : ℤ :=
  if h : ∃ (x : Fin 5 → E) (π : Equiv.Perm (Fin 5)), K.IsOrderedFace x ∧ flag c x ∘ π = v then
    (Equiv.Perm.sign h.choose_spec.choose : ℤ) * ω.toFun h.choose
  else 0

omit hdim in
theorem derivedSign_flag (hc : IsCentreMap K c) (ω : K.Orientation 4) {x : Fin 5 → E}
    (hx : K.IsOrderedFace x) (π : Equiv.Perm (Fin 5)) :
    derivedSign (c := c) ω (flag c x ∘ π) = (Equiv.Perm.sign π : ℤ) * ω.toFun x := by
  have h : ∃ (y : Fin 5 → E) (ρ : Equiv.Perm (Fin 5)),
      K.IsOrderedFace y ∧ flag c y ∘ ρ = flag c x ∘ π := ⟨x, π, hx, rfl⟩
  obtain ⟨e1, e2⟩ := eq_of_flag_perm_eq hc h.choose_spec.choose_spec.1 hx
    h.choose_spec.choose_spec.2
  rw [derivedSign, dif_pos h, e1]
  exact congrArg _ (congrArg _ e2)

variable (ω : K.Orientation 4)

/-- The orientation of the derived subdivision. -/
def derivedOrientation : (derived K c hc).Orientation 4 where
  toFun := derivedSign (c := c) ω
  toFun_eq_zero v hv := dif_neg fun ⟨x, π, hx, e⟩ =>
    hv (e ▸ (isOrderedFace_comp_perm _ π).2 (isOrderedFace_flag hx))
  toFun_eq_one_or v hv := by
    obtain ⟨x, π, hx, rfl⟩ := exists_flag_perm hc hdim hv
    rw [derivedSign_flag hc ω hx π]
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;>
      rcases ω.toFun_eq_one_or x hx with h' | h' <;> simp [h, h']
  toFun_comp_perm v ρ := by
    by_cases hv : (derived K c hc).IsOrderedFace v
    · obtain ⟨x, π, hx, rfl⟩ := exists_flag_perm hc hdim hv
      rw [Function.comp_assoc, ← Equiv.Perm.coe_mul, derivedSign_flag hc ω hx,
        derivedSign_flag hc ω hx, Equiv.Perm.sign_mul, Units.val_mul]
      ring
    · have h0 : ∀ w, ¬(derived K c hc).IsOrderedFace w → derivedSign (c := c) ω w = 0 :=
        fun w hw => dif_neg fun ⟨x, π, hx, e⟩ =>
          hw (e ▸ (isOrderedFace_comp_perm _ π).2 (isOrderedFace_flag hx))
      rw [h0 v hv, h0 _ (mt (isOrderedFace_comp_perm v ρ).1 hv), mul_zero]
  opposite a b g hab _ ha hb := by
    obtain ⟨x, π, hx, hxa⟩ := exists_flag_perm hc hdim ha
    obtain ⟨y, ρ, hy, hyb⟩ := exists_flag_perm hc hdim hb
    have hk : ∀ k : Fin 4, π k.succ = ρ k.succ := fun k => by
      rw [← centreColour_flag hc hx (π k.succ), ← centreColour_flag hc hy (ρ k.succ)]
      exact congrArg _ ((congrFun hxa k.succ).trans (congrFun hyb k.succ).symm)
    have hπ : π = ρ := Equiv.ext fun i => by
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
      · obtain ⟨l, hl⟩ := ρ.surjective (π 0)
        rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨m, rfl⟩
        · exact hl.symm
        · exact absurd (π.injective ((hk m).trans hl)) (Fin.succ_ne_zero m)
      · exact hk k
    subst hπ
    set j := π 0
    have himg : ∀ i, i ≠ j → (Iic i).image x = (Iic i).image y := fun i hi => by
      obtain ⟨l, rfl⟩ := π.surjective i
      rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩
      · exact absurd rfl hi
      · exact hc.injOn (image_Iic_mem hx _) (image_Iic_mem hy _)
          ((congrFun hxa k.succ).trans (congrFun hyb k.succ).symm)
    have hne : x ≠ y := by
      rintro rfl
      exact hab ((congrFun hxa 0).symm.trans (congrFun hyb 0))
    suffices h : ω.toFun y = -ω.toFun x by
      rw [← hxa, ← hyb, derivedSign_flag hc ω hx, derivedSign_flag hc ω hy, h]
      ring
    have hlast : ∀ z : Fin 5 → E, (Iic (4 : Fin 5)).image z = univ.image z := fun z => rfl
    by_cases hj : j = 4
    · have heq : ∀ i : Fin 4, x i.castSucc = y i.castSucc := fun i =>
        eq_of_image_Iic_eq hx.1 _ fun k hk => himg k fun e => by
          have := i.isLt
          have := Fin.le_def.1 hk
          rw [e, hj] at this
          simp at this
          omega
      have hx' := (isOrderedFace_comp_perm x (Fin.last 4).cycleRange.symm).2 hx
      have hy' := (isOrderedFace_comp_perm y (Fin.last 4).cycleRange.symm).2 hy
      have ec : ∀ z : Fin 5 → E,
          z ∘ ⇑(Fin.last 4).cycleRange.symm = Fin.cons (z 4) (z ∘ Fin.castSucc) := fun z => by
        funext k
        refine Fin.cases ?_ (fun l => ?_) k
        · simp [Fin.cycleRange_symm_zero]
        · rw [Function.comp_apply, Fin.cycleRange_symm_succ, Fin.succAbove_last]; rfl
      have hg : x ∘ Fin.castSucc = y ∘ Fin.castSucc := funext heq
      rw [ec] at hx' hy'
      rw [← hg] at hy'
      have := ω.opposite (x 4) (y 4) (x ∘ Fin.castSucc) (fun e => hne (funext fun i => by
        induction i using Fin.lastCases with
        | last => exact e
        | cast i => exact heq i))
        (K.down_closed hx.2 (by rw [← image_image]; exact image_subset_image (subset_univ _))
          (univ_nonempty.image _)) hx' hy'
      rw [← ec, ω.toFun_comp_perm, hg, ← ec, ω.toFun_comp_perm, ← mul_neg] at this
      rw [mul_left_cancel₀ (Units.ne_zero _) this, neg_neg]
    · have hu : univ.image x = univ.image y := hlast x ▸ hlast y ▸ himg 4 (Ne.symm hj)
      have hr : ∀ i, ∃ k, x k = y i := fun i => by
        obtain ⟨k, -, hk⟩ := mem_image.1 (hu ▸ mem_image_of_mem y (mem_univ i))
        exact ⟨k, hk⟩
      choose ρ hρ using hr
      have hρi : Function.Injective ρ := fun i k h => hy.1 (by rw [← hρ, ← hρ, h])
      set σ := Equiv.ofBijective ρ (Finite.injective_iff_bijective.1 hρi)
      have hyx : y = x ∘ σ := funext fun i => (hρ i).symm
      rcases sign_eq_neg_one_of_image_Iic σ j fun i hi => image_injective hx.1 (by
        rw [image_image, ← hyx]; exact (himg i hi).symm) with h | h
      · exact absurd (by rw [hyx, h]; rfl) hne
      · rw [hyx, ω.toFun_comp_perm, h]
        simp

theorem derivedOrientation_flag {x : Fin 5 → E} (hx : K.IsOrderedFace x) :
    (derivedOrientation hc hdim ω).toFun (flag c x) = ω.toFun x :=
  (derivedSign_flag hc ω hx 1).trans (by simp)

omit hdim in
/-- A map sending each centre into its face approximates the identity. -/
theorem isApproximation_of_centres {s : E → E} (hs : ∀ r ∈ K.faces, s (c r) ∈ r) :
    IsApproximation (derived K c hc) K id s := by
  refine ⟨fun y hy => (isSubdivision_derived hc).space_eq ▸ hy, fun a ha z hz b hb hzb => ?_⟩
  obtain ⟨C, hC, hne, rfl⟩ := mem_derived.1 ha
  obtain ⟨w, hw, hw1, hwz⟩ := hz
  obtain ⟨t, ht, htop⟩ := hC.exists_top hne
  have hinj : Set.InjOn c C := fun r hr r' hr' h => hc.injOn (hC.1 r hr) (hC.1 r' hr') h
  rw [sum_image hinj] at hw1 hwz
  obtain ⟨-, hbary⟩ := hc.bary_sum (hC.1 t ht) (fun r hr => ⟨hC.1 r hr, htop r hr⟩)
    (l := fun r => w (c r)) (fun r hr => (hw _ (mem_image_of_mem c hr)).le) hw1
  intro y hy
  rw [image_image] at hy
  obtain ⟨r, hr, rfl⟩ := mem_image.1 hy
  by_contra hb'
  have h0 : bary K (s (c r)) z = 0 :=
    (bary_spec hb (by simpa using hzb)).2.1 _ hb'
  rw [← hwz, hbary] at h0
  have hnn : ∀ q ∈ C, 0 ≤ w (c q) * bary K (s (c r)) (c q) := fun q hq =>
    mul_nonneg (hw _ (mem_image_of_mem c hq)).le
      ((bary_spec (hC.1 q hq) (openFace_subset_convexHull q (hc q (hC.1 q hq)))).1 _)
  exact (mul_pos (hw _ (mem_image_of_mem c hr))
    ((bary_pos_iff (hC.1 r hr) (hc r (hC.1 r hr)) _).2 (hs r (hC.1 r hr)))).ne'
    ((sum_eq_zero_iff_of_nonneg hnn).1 h0 r hr)

/-- **The signature is kept.** -/
theorem signature_derivedOrientation (hK : K.faces.Finite)
    (hb : ((derived K c hc).boundary 4).space = (K.boundary 4).space) :
    (derivedOrientation hc hdim ω).signature = ω.signature := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : E → E, ∀ r ∈ K.faces, s (c r) ∈ r :=
    ⟨fun z => if h : (Function.invFunOn c K.faces z).Nonempty then h.choose else z, fun r hr => by
      have e : Function.invFunOn c K.faces (c r) = r := hc.injOn.leftInvOn_invFunOn hr
      simp only
      rw [dif_pos (e.symm ▸ K.nonempty_of_mem_faces hr)]
      exact e.subset (Exists.choose_spec _)⟩
  set D := derived K c hc
  have hD : D.faces.Finite := finite_derived hK
  have hsp : D.space = K.space := (isSubdivision_derived hc).space_eq
  have hsub : ∀ M : SimplicialComplex ℝ E, (M.boundary 4).faces ⊆ M.faces := fun M _ h => h.1
  have happ := isApproximation_of_centres hc hs
  have hbij := bijective_map_of_isApproximation (n := 1) (h := id) (h' := id) hD hK (hsub D)
    (hsub K) continuousOn_id continuousOn_id (fun y hy => hsp ▸ hy) (fun y hy => hsp.symm ▸ hy)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun y hy => hb ▸ hy) (fun y hy => hb.symm ▸ hy) happ
  refine signature_eq_of_pullback hD hK _ ω _ hbij fun w hw => ?_
  obtain ⟨x, ⟨hxt, hxs⟩, huniq⟩ := existsUnique_flag_map (n := 4) hs _ hw.2
    (by rw [card_image_of_injective _ hw.1]; simp)
  have hxi : Function.Injective x := fun a b h =>
    injOn_of_card_image_eq (s := univ) (by rw [hxt, card_image_of_injective _ hw.1]) (by simp)
      (by simp) h
  have hxf : K.IsOrderedFace x := ⟨hxi, hxt.symm ▸ hw.2⟩
  have hr : ∀ i, ∃ k, x k = w i := fun i => by
    obtain ⟨k, -, hk⟩ := mem_image.1 (hxt.symm ▸ mem_image_of_mem w (mem_univ i))
    exact ⟨k, hk⟩
  choose ρ hρ using hr
  set σ := Equiv.ofBijective ρ (Finite.injective_iff_bijective.1
    fun i k h => hw.1 (by rw [← hρ, ← hρ, h]))
  have hwx : w = x ∘ σ := funext fun i => (hρ i).symm
  rw [show (listings 4 hD).filter (fun v => s ∘ v = w) = {flag c x ∘ σ} from ?_, sum_singleton]
  · show derivedSign (c := c) ω _ = _
    rw [derivedSign_flag hc ω hxf, hwx, ω.toFun_comp_perm]
  · ext v
    simp only [mem_filter, mem_listings, mem_singleton]
    constructor
    · rintro ⟨hv, hvw⟩
      obtain ⟨y, π, hy, rfl⟩ := exists_flag_perm hc hdim hv
      have hinj : Function.Injective (s ∘ flag c y) := by
        refine (Function.Injective.of_comp_iff' _ π.bijective).1 ?_
        rw [Function.comp_assoc, hvw]
        exact hw.1
      have hfix : s ∘ flag c y = y := funext fun i => by
        induction i using WellFoundedLT.induction with | _ i ih => ?_
        obtain ⟨k, hk, hky⟩ := mem_image.1 (hs _ (image_Iic_mem hy i))
        rcases (mem_Iic.1 hk).eq_or_lt with rfl | hlt
        · exact hky.symm
        · exact absurd (hinj ((ih k hlt).trans hky)) hlt.ne
      have hyw : y ∘ π = w := by rw [← hfix, Function.comp_assoc, hvw]
      obtain rfl : y = x := huniq y ⟨by
        rw [← hyw, ← image_image, image_univ_of_surjective π.surjective], hfix⟩
      rw [show σ = π from Equiv.ext fun i => hxi
        ((congrFun hwx i).symm.trans (congrFun hyw i).symm)]
    · rintro rfl
      exact ⟨(isOrderedFace_comp_perm _ σ).2 (isOrderedFace_flag hxf), by
        rw [← Function.comp_assoc, hxs, hwx]⟩

end ShadowSignature
