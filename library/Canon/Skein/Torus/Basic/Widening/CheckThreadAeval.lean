import Canon.Skein.Torus.Basic


noncomputable section

open Set unitInterval
open scoped Polynomial Manifold

namespace Kauffman.TorusThreadAeval


section Reduction

variable (o : ManifoldOrientation (SmoothTorus.model.prod 𝓘(ℝ, ℝ))
    ((Circle × Circle) × Ioo (-1 : ℝ) 1))
  (R : Type*) [CommRing R] (A : Rˣ)

theorem of_cable_zero_torus (K : FramedLink ((Circle × Circle) × Ioo (-1 : ℝ) 1)) :
    SkeinAlgebra.of _ o R A (K.cable fun _ => 0) = 1 := by
  have h : stackRel _ o R A (FreeAlgebra.ι R (Quot.mk _ (K.cable fun _ => 0))) 1 :=
    Or.inr (Or.inl ⟨K.cable fun _ => 0,
      eq_empty_of_forall_notMem fun _ ⟨a, _⟩ => a.2.elim0, rfl, rfl⟩)
  exact (RingQuot.mkAlgHom_rel R h).trans (map_one _)

theorem of_cable_one_torus (K : FramedLink ((Circle × Circle) × Ioo (-1 : ℝ) 1)) :
    SkeinAlgebra.of _ o R A (K.cable fun _ => 1) = SkeinAlgebra.of _ o R A K := by
  have hp (j : Fin 1) (x : Circle × unitInterval × unitInterval) :
      FramedLink.parallelCopy 1 j x = x := by
    refine Prod.ext rfl (Prod.ext (Subtype.ext ?_) rfl)
    show (((1 : ℕ) : ℝ) - 1 + 2 * ((j : ℕ) : ℝ) + (x.2.1 : ℝ)) / (4 * ((1 : ℕ) : ℝ) - 3) = x.2.1
    rw [Fin.fin_one_eq_zero j]; norm_num
  have hr : (K.cable fun _ => 1).ribbon = K.ribbon := by
    ext y
    constructor
    · rintro ⟨⟨k, j⟩, θ, s, rfl⟩
      exact ⟨k, θ, s, congrArg (K.toFun k) (hp j _).symm⟩
    · rintro ⟨k, θ, s, rfl⟩
      exact ⟨⟨k, 0⟩, θ, s, congrArg (K.toFun k) (hp 0 _)⟩
  have hiso : FramedLink.Isotopic (K.cable fun _ => 1) K := by
    unfold FramedLink.Isotopic
    refine ⟨ContinuousMap.id _, ContinuousMap.HomotopicWith.refl _ ?_, ?_⟩
    · exact ⟨Homeomorph.refl _, rfl⟩
    · rw [ContinuousMap.coe_id, image_id, hr]
  rw [SkeinAlgebra.of, SkeinAlgebra.of, Quot.sound hiso]

end Reduction


section Moves

variable {M : Type*} [TopologicalSpace M]

def homeoPush (e : M ≃ₜ M) (L : FramedLink M) : FramedLink M where
  ι := L.ι
  toFun k := ContinuousMap.comp ⟨e, e.continuous⟩ (L.toFun k)
  injective := fun _ _ h => L.injective (e.injective h)

theorem homeoPush_ribbon (e : M ≃ₜ M) (L : FramedLink M) :
    (homeoPush e L).ribbon = e '' L.ribbon := by
  ext y
  constructor
  · rintro ⟨k, θ, s, rfl⟩
    exact ⟨_, ⟨k, θ, s, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨k, θ, s, rfl⟩, rfl⟩
    exact ⟨k, θ, s, rfl⟩

theorem isotopic_homeoPush (Φ : I → M ≃ₜ M) (hΦ : Continuous fun q : I × M => Φ q.1 q.2)
    (h0 : ∀ x, Φ 0 x = x) (L : FramedLink M) : FramedLink.Isotopic L (homeoPush (Φ 1) L) := by
  refine ⟨⟨Φ 1, (Φ 1).continuous⟩, ⟨{
    toFun := fun q => Φ q.1 q.2
    continuous_toFun := hΦ
    map_zero_left := h0
    map_one_left := fun _ => rfl
    prop' := fun t => ⟨Φ t, rfl⟩ }⟩, ?_⟩
  rw [homeoPush_ribbon]
  rfl

theorem isotopic_of_ribbon_eq (L L' : FramedLink M) (h : L.ribbon = L'.ribbon) :
    FramedLink.Isotopic L L' :=
  ⟨ContinuousMap.id _, ContinuousMap.HomotopicWith.refl _ ⟨Homeomorph.refl _, rfl⟩,
    by rw [ContinuousMap.coe_id, image_id, h]⟩

def restrictLink (L : FramedLink M) (S : Set L.ι) : FramedLink M where
  ι := S
  fintype := Fintype.ofFinite S
  toFun k := L.toFun k.1
  injective := fun a b h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (@L.injective (a.1.1, a.2) (b.1.1, b.2) h)
    exact Prod.ext (Subtype.ext h1) h2

theorem ribbon_eq_union_restrictLink (L : FramedLink M) (S : Set L.ι) :
    L.ribbon = (restrictLink L S).ribbon ∪ (restrictLink L Sᶜ).ribbon := by
  ext x
  constructor
  · rintro ⟨k, θ, s, rfl⟩
    by_cases hk : k ∈ S
    · exact Or.inl ⟨⟨k, hk⟩, θ, s, rfl⟩
    · exact Or.inr ⟨⟨k, hk⟩, θ, s, rfl⟩
  · rintro (⟨k, θ, s, rfl⟩ | ⟨k, θ, s, rfl⟩)
    · exact ⟨k.1, θ, s, rfl⟩
    · exact ⟨k.1, θ, s, rfl⟩

theorem ribbon_restrictLink_of_forall (L : FramedLink M) (S : Set L.ι) (hS : ∀ k, k ∈ S) :
    (restrictLink L S).ribbon = L.ribbon := by
  ext x
  constructor
  · rintro ⟨k, θ, s, rfl⟩
    exact ⟨k.1, θ, s, rfl⟩
  · rintro ⟨k, θ, s, rfl⟩
    exact ⟨⟨k, hS k⟩, θ, s, rfl⟩

end Moves


def heightLift (a h : ℝ) : ℝ := (h + a) / (1 + a * h)

theorem heightLift_den_pos {a h : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (hh : h ∈ Ioo (-1 : ℝ) 1) :
    0 < 1 + a * h := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hh1, hh2⟩ := hh
  nlinarith [mul_pos (show (0 : ℝ) < 1 + a by linarith) (show (0 : ℝ) < 1 + h by linarith),
    mul_pos (show (0 : ℝ) < 1 - a by linarith) (show (0 : ℝ) < 1 - h by linarith)]

theorem heightLift_mem {a h : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (hh : h ∈ Ioo (-1 : ℝ) 1) :
    heightLift a h ∈ Ioo (-1 : ℝ) 1 := by
  have hd := heightLift_den_pos ha hh
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hh1, hh2⟩ := hh
  refine ⟨(lt_div_iff₀ hd).2 ?_, (div_lt_one hd).2 ?_⟩
  · nlinarith [mul_pos (show (0 : ℝ) < 1 + a by linarith) (show (0 : ℝ) < 1 + h by linarith)]
  · nlinarith [mul_pos (show (0 : ℝ) < 1 - a by linarith) (show (0 : ℝ) < 1 - h by linarith)]

theorem heightLift_neg_heightLift {a h : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1)
    (hh : h ∈ Ioo (-1 : ℝ) 1) : heightLift (-a) (heightLift a h) = h := by
  have hd := (heightLift_den_pos ha hh).ne'
  have ha2 : 1 - a ^ 2 ≠ 0 := by nlinarith [ha.1, ha.2]
  have e1 : (h + a) / (1 + a * h) + -a = h * (1 - a ^ 2) / (1 + a * h) := by
    rw [eq_div_iff hd, add_mul, div_mul_cancel₀ _ hd]; ring
  have e2 : 1 + -a * ((h + a) / (1 + a * h)) = (1 - a ^ 2) / (1 + a * h) := by
    rw [eq_div_iff hd, add_mul, mul_assoc, div_mul_cancel₀ _ hd]; ring
  unfold heightLift
  rw [e1, e2]
  field_simp
  exact mul_div_cancel_right₀ h (by rw [mul_comm]; exact hd)

theorem heightLift_zero (a : ℝ) : heightLift a 0 = a := by
  simp only [heightLift, zero_add, mul_zero, add_zero, div_one]

section Vertical

variable {F : Type*} [TopologicalSpace F]

def heightMap (a : C(F, ℝ)) (ha : ∀ x, a x ∈ Ioo (-1 : ℝ) 1) :
    C(F × Ioo (-1 : ℝ) 1, F × Ioo (-1 : ℝ) 1) where
  toFun p := (p.1, ⟨heightLift (a p.1) p.2, heightLift_mem (ha p.1) p.2.2⟩)
  continuous_toFun := by
    refine continuous_fst.prodMk (Continuous.subtype_mk ?_ _)
    exact ((continuous_subtype_val.comp continuous_snd).add (a.continuous.comp continuous_fst)).div
      (continuous_const.add ((a.continuous.comp continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd)))
      fun p => (heightLift_den_pos (ha p.1) p.2.2).ne'

def heightHomeomorph (a : C(F, ℝ)) (ha : ∀ x, a x ∈ Ioo (-1 : ℝ) 1) :
    (F × Ioo (-1 : ℝ) 1) ≃ₜ (F × Ioo (-1 : ℝ) 1) where
  toFun := heightMap a ha
  invFun := heightMap ⟨fun x => -a x, a.continuous.neg⟩ fun x => by
    obtain ⟨h1, h2⟩ := ha x
    exact ⟨show -1 < -a x by linarith, show -a x < 1 by linarith⟩
  left_inv p := by
    refine Prod.ext rfl (Subtype.ext ?_)
    exact heightLift_neg_heightLift (ha p.1) p.2.2
  right_inv p := by
    have hna : -a p.1 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [(ha p.1).2], by linarith [(ha p.1).1]⟩
    refine Prod.ext rfl (Subtype.ext ?_)
    show heightLift (a p.1) (heightLift (-a p.1) p.2) = p.2
    have := heightLift_neg_heightLift hna p.2.2
    rwa [neg_neg] at this
  continuous_toFun := (heightMap a ha).continuous
  continuous_invFun := (heightMap _ _).continuous

theorem smul_mem_Ioo {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (t : I) :
    (t : ℝ) * a ∈ Ioo (-1 : ℝ) 1 := by
  obtain ⟨t0, t1⟩ := t.2
  obtain ⟨ha1, ha2⟩ := ha
  constructor <;> nlinarith

def heightPush (a : C(F, ℝ)) (ha : ∀ x, a x ∈ Ioo (-1 : ℝ) 1)
    (L : FramedLink (F × Ioo (-1 : ℝ) 1)) : FramedLink (F × Ioo (-1 : ℝ) 1) where
  ι := L.ι
  toFun k := (heightMap a ha).comp (L.toFun k)
  injective := fun _ _ h => L.injective ((heightHomeomorph a ha).injective h)

theorem heightPush_ribbon (a : C(F, ℝ)) (ha : ∀ x, a x ∈ Ioo (-1 : ℝ) 1)
    (L : FramedLink (F × Ioo (-1 : ℝ) 1)) :
    (heightPush a ha L).ribbon = heightMap a ha '' L.ribbon := by
  ext y
  constructor
  · rintro ⟨k, θ, s, rfl⟩
    exact ⟨_, ⟨k, θ, s, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨k, θ, s, rfl⟩, rfl⟩
    exact ⟨k, θ, s, rfl⟩

theorem isotopic_heightPush (a : C(F, ℝ)) (ha : ∀ x, a x ∈ Ioo (-1 : ℝ) 1)
    (L : FramedLink (F × Ioo (-1 : ℝ) 1)) : FramedLink.Isotopic L (heightPush a ha L) := by
  have hta (t : I) (x : F) : (t : ℝ) * a x ∈ Ioo (-1 : ℝ) 1 := smul_mem_Ioo (ha x) t
  refine ⟨heightMap a ha, ⟨{
    toFun := fun q => (q.2.1, ⟨heightLift ((q.1 : ℝ) * a q.2.1) q.2.2,
      heightLift_mem (hta q.1 q.2.1) q.2.2.2⟩)
    continuous_toFun := by
      refine (continuous_fst.comp continuous_snd).prodMk (Continuous.subtype_mk ?_ _)
      have hc : Continuous fun q : I × (F × Ioo (-1 : ℝ) 1) => (q.1 : ℝ) * a q.2.1 :=
        (continuous_subtype_val.comp continuous_fst).mul
          (a.continuous.comp (continuous_fst.comp continuous_snd))
      have hh : Continuous fun q : I × (F × Ioo (-1 : ℝ) 1) => (q.2.2 : ℝ) :=
        continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
      exact (hh.add hc).div (continuous_const.add (hc.mul hh))
        fun q => (heightLift_den_pos (hta q.1 q.2.1) q.2.2.2).ne'
    map_zero_left := fun p => by
      refine Prod.ext rfl (Subtype.ext ?_)
      show heightLift ((0 : ℝ) * a p.1) p.2 = p.2
      rw [zero_mul, heightLift]
      simp only [add_zero, zero_mul, div_one]
    map_one_left := fun p => by
      refine Prod.ext rfl (Subtype.ext ?_)
      show heightLift ((1 : ℝ) * a p.1) p.2 = heightLift (a p.1) p.2
      rw [one_mul]
    prop' := fun t => ⟨heightHomeomorph ⟨fun x => (t : ℝ) * a x,
      continuous_const.mul a.continuous⟩ (hta t), rfl⟩ }⟩, ?_⟩
  rw [heightPush_ribbon]

end Vertical


def annulusMap (p q : ℤ) (z w : Circle) : Circle × Circle :=
  (z ^ p * w ^ (-Int.gcdB p q), z ^ q * w ^ Int.gcdA p q)

def annulusCoord (p q : ℤ) : C(Circle × Circle, Circle) :=
  ⟨fun x => x.1 ^ (-q) * x.2 ^ p, (continuous_fst.zpow (-q)).mul (continuous_snd.zpow p)⟩

theorem annulusCoord_annulusMap (p q : ℤ) (h : Int.gcd p q = 1) (z w : Circle) :
    annulusCoord p q (annulusMap p q z w) = w := by
  have hb : p * Int.gcdA p q + q * Int.gcdB p q = 1 := by rw [← Int.gcd_eq_gcd_ab, h]; rfl
  show (z ^ p * w ^ (-Int.gcdB p q)) ^ (-q) * (z ^ q * w ^ Int.gcdA p q) ^ p = w
  simp only [mul_zpow, ← zpow_mul]
  rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add, show p * -q + q * p = 0 by ring,
    show -Int.gcdB p q * -q + Int.gcdA p q * p = 1 by linear_combination hb, zpow_zero, zpow_one,
    one_mul]

theorem annulusMap_mul (p q : ℤ) (z w ρ : Circle) :
    ((annulusMap p q z w).1 * ρ ^ (-Int.gcdB p q), (annulusMap p q z w).2 * ρ ^ Int.gcdA p q) =
      annulusMap p q z (w * ρ) := by
  simp only [annulusMap, mul_zpow, mul_assoc]

def arcCoord (p q : ℤ) : C(Circle × Circle, ℝ) :=
  ⟨fun x => Real.arcsin ((annulusCoord p q x : ℂ)).im,
    Real.continuous_arcsin.comp
      (Complex.continuous_im.comp (continuous_subtype_val.comp (annulusCoord p q).continuous))⟩

theorem arcCoord_annulusMap (p q : ℤ) (h : Int.gcd p q = 1) (z : Circle) {y : ℝ}
    (hy : y ∈ Icc (-1 / 2 : ℝ) (1 / 2)) : arcCoord p q (annulusMap p q z (Circle.exp y)) = y := by
  have hpi := Real.two_le_pi
  show Real.arcsin ((annulusCoord p q (annulusMap p q z (Circle.exp y)) : ℂ)).im = y
  rw [annulusCoord_annulusMap p q h, Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
    Real.arcsin_sin (by linarith [hy.1]) (by linarith [hy.2])]

theorem arcCoord_mem (p q : ℤ) (x : Circle × Circle) : arcCoord p q x ∈ Icc (-2 : ℝ) 2 := by
  have h1 := Real.neg_pi_div_two_le_arcsin ((annulusCoord p q x : ℂ)).im
  have h2 := Real.arcsin_le_pi_div_two ((annulusCoord p q x : ℂ)).im
  have h4 := Real.pi_le_four
  exact ⟨by show -2 ≤ Real.arcsin _; linarith, by show Real.arcsin _ ≤ 2; linarith⟩

def flatSet (p q : ℤ) (Y : Set ℝ) : Set ((Circle × Circle) × Ioo (-1 : ℝ) 1) :=
  {x | ∃ z : Circle, ∃ y ∈ Y, x.1 = annulusMap p q z (Circle.exp y) ∧ (x.2 : ℝ) = 0}


section Split

variable (o : ManifoldOrientation (SmoothTorus.model.prod 𝓘(ℝ, ℝ))
    ((Circle × Circle) × Ioo (-1 : ℝ) 1))
  (R : Type*) [CommRing R] (A : Rˣ)

theorem of_eq_mul_restrictLink (L : FramedLink ((Circle × Circle) × Ioo (-1 : ℝ) 1))
    (S : Set L.ι) (a : C(Circle × Circle, ℝ)) (ha : ∀ x, a x ∈ Ioo (-1 : ℝ) 1)
    (hpos : ∀ x ∈ (restrictLink L S).ribbon, 0 < heightLift (a x.1) x.2)
    (hneg : ∀ x ∈ (restrictLink L Sᶜ).ribbon, heightLift (a x.1) x.2 < 0) :
    SkeinAlgebra.of _ o R A L =
      SkeinAlgebra.of _ o R A (restrictLink L S) * SkeinAlgebra.of _ o R A (restrictLink L Sᶜ) := by
  have h₁ : ∀ x ∈ (heightPush a ha (restrictLink L S)).ribbon, 0 < (x.2 : ℝ) := by
    rw [heightPush_ribbon]
    rintro _ ⟨y, hy, rfl⟩
    exact hpos y hy
  have h₂ : ∀ x ∈ (heightPush a ha (restrictLink L Sᶜ)).ribbon, (x.2 : ℝ) < 0 := by
    rw [heightPush_ribbon]
    rintro _ ⟨y, hy, rfl⟩
    exact hneg y hy
  have h₃ : (heightPush a ha L).ribbon = (heightPush a ha (restrictLink L S)).ribbon ∪
      (heightPush a ha (restrictLink L Sᶜ)).ribbon := by
    rw [heightPush_ribbon, heightPush_ribbon, heightPush_ribbon, ribbon_eq_union_restrictLink L S,
      image_union]
  have hmul := (map_mul (RingQuot.mkAlgHom R (stackRel (Circle × Circle) o R A)) _ _).symm.trans
    (RingQuot.mkAlgHom_rel R (s := stackRel (Circle × Circle) o R A)
      (Or.inl ⟨_, _, _, h₁, h₂, h₃, rfl, rfl⟩))
  have e (L' : FramedLink ((Circle × Circle) × Ioo (-1 : ℝ) 1)) :
      SkeinAlgebra.of _ o R A L' = SkeinAlgebra.of _ o R A (heightPush a ha L') := by
    rw [SkeinAlgebra.of, SkeinAlgebra.of, Quot.sound (isotopic_heightPush a ha L')]
  rw [e L, e (restrictLink L S), e (restrictLink L Sᶜ)]
  exact hmul.symm

def splitHeight (p q : ℤ) (n : ℕ) : C(Circle × Circle, ℝ) :=
  ⟨fun x => (Real.sin (((n : ℝ) + 1) / (4 * n + 1) - 1 / 2) - ((annulusCoord p q x : ℂ)).im) / 3,
    by
      refine (continuous_const.sub ?_).div_const _
      exact Complex.continuous_im.comp (continuous_subtype_val.comp (annulusCoord p q).continuous)⟩

theorem splitHeight_mem (p q : ℤ) (n : ℕ) (x : Circle × Circle) :
    splitHeight p q n x ∈ Ioo (-1 : ℝ) 1 := by
  have h1 := Real.abs_sin_le_one (((n : ℝ) + 1) / (4 * n + 1) - 1 / 2)
  have h2 : |((annulusCoord p q x : ℂ)).im| ≤ 1 :=
    (Complex.abs_im_le_norm _).trans (Circle.norm_coe _).le
  rw [abs_le] at h1 h2
  show (Real.sin (((n : ℝ) + 1) / (4 * n + 1) - 1 / 2) - ((annulusCoord p q x : ℂ)).im) / 3 ∈ _
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem splitHeight_torusAnnuli (p q : ℤ) (n : ℕ) (k : (torusAnnuli p q).ι) (θ : Circle)
    (s : I) : splitHeight p q n ((torusAnnuli p q).toFun k (θ, s)) =
      (Real.sin (((n : ℝ) + 1) / (4 * n + 1) - 1 / 2) - Real.sin ((s : ℝ) - 1 / 2)) / 3 := by
  show (Real.sin (((n : ℝ) + 1) / (4 * n + 1) - 1 / 2) -
    ((annulusCoord p q (annulusMap p q θ (Circle.exp ((s : ℝ) - 1 / 2))) : ℂ)).im) / 3 = _
  rw [annulusCoord_annulusMap p q k.2, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

theorem of_cable_succ_eq_mul (p q : ℤ) (n : ℕ) :
    SkeinAlgebra.of _ o R A ((torusAnnuli p q).blackboard.cable fun _ => n + 1) =
      SkeinAlgebra.of _ o R A (restrictLink ((torusAnnuli p q).blackboard.cable fun _ => n + 1)
        {k | (k.2 : ℕ) = 0}) *
      SkeinAlgebra.of _ o R A (restrictLink ((torusAnnuli p q).blackboard.cable fun _ => n + 1)
        {k | (k.2 : ℕ) = 0}ᶜ) := by
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hd : (0 : ℝ) < 4 * n + 1 := by linarith
  have hs : ((n : ℝ) + 1) / (4 * n + 1) ≤ 1 := (div_le_one hd).2 (by linarith)
  have hs0 : 0 ≤ ((n : ℝ) + 1) / (4 * n + 1) := div_nonneg (by linarith) hd.le
  refine of_eq_mul_restrictLink o R A _ _ (splitHeight p q n) (splitHeight_mem p q n) ?_ ?_
  · rintro _ ⟨⟨⟨k, j⟩, hj⟩, θ, r, rfl⟩
    have hj0 : ((j : ℕ) : ℝ) = 0 := by exact_mod_cast hj
    show 0 < heightLift (splitHeight p q n ((torusAnnuli p q).toFun k
      (θ, (FramedLink.parallelCopy (n + 1) j (θ, FramedLink.band r, ⟨1 / 2, by norm_num,
        by norm_num⟩)).2.1))) ((1 / 2 : ℝ) - 1 / 2)
    rw [sub_self, heightLift_zero, splitHeight_torusAnnuli p q n k θ]
    have hr := r.2
    have hc : ((FramedLink.parallelCopy (n + 1) j (θ, FramedLink.band r, ⟨1 / 2, by norm_num,
        by norm_num⟩)).2.1 : ℝ) = (((n + 1 : ℕ) : ℝ) - 1 + 2 * ((j : ℕ) : ℝ) +
          (1 + 2 * (r : ℝ)) / 4) / (4 * ((n + 1 : ℕ) : ℝ) - 3) := rfl
    rw [hc, hj0]
    push_cast
    have hlt : ((n : ℝ) + 1 - 1 + 2 * 0 + (1 + 2 * (r : ℝ)) / 4) / (4 * ((n : ℝ) + 1) - 3) <
        ((n : ℝ) + 1) / (4 * n + 1) := by
      rw [show 4 * ((n : ℝ) + 1) - 3 = 4 * n + 1 by ring]
      exact div_lt_div_of_pos_right (by linarith [hr.2]) hd
    have hge : 0 ≤ ((n : ℝ) + 1 - 1 + 2 * 0 + (1 + 2 * (r : ℝ)) / 4) / (4 * ((n : ℝ) + 1) - 3) :=
      div_nonneg (by linarith [hr.1]) (by linarith)
    have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith)
      (sub_lt_sub_right hlt (1 / 2))
    linarith
  · rintro _ ⟨⟨⟨k, j⟩, hj⟩, θ, r, rfl⟩
    have hj1 : (1 : ℝ) ≤ ((j : ℕ) : ℝ) := by
      have : (j : ℕ) ≠ 0 := hj
      exact_mod_cast Nat.one_le_iff_ne_zero.2 this
    have hjn : ((j : ℕ) : ℝ) + 1 ≤ n + 1 := by exact_mod_cast j.2
    show heightLift (splitHeight p q n ((torusAnnuli p q).toFun k
      (θ, (FramedLink.parallelCopy (n + 1) j (θ, FramedLink.band r, ⟨1 / 2, by norm_num,
        by norm_num⟩)).2.1))) ((1 / 2 : ℝ) - 1 / 2) < 0
    rw [sub_self, heightLift_zero, splitHeight_torusAnnuli p q n k θ]
    have hr := r.2
    have hc : ((FramedLink.parallelCopy (n + 1) j (θ, FramedLink.band r, ⟨1 / 2, by norm_num,
        by norm_num⟩)).2.1 : ℝ) = (((n + 1 : ℕ) : ℝ) - 1 + 2 * ((j : ℕ) : ℝ) +
          (1 + 2 * (r : ℝ)) / 4) / (4 * ((n + 1 : ℕ) : ℝ) - 3) := rfl
    have hle1 := ((FramedLink.parallelCopy (n + 1) j (θ, FramedLink.band r, ⟨1 / 2, by norm_num,
        by norm_num⟩)).2.1).2.2
    rw [hc] at hle1 ⊢
    push_cast at hle1 ⊢
    have hlt : ((n : ℝ) + 1) / (4 * n + 1) <
        ((n : ℝ) + 1 - 1 + 2 * ((j : ℕ) : ℝ) + (1 + 2 * (r : ℝ)) / 4) /
          (4 * ((n : ℝ) + 1) - 3) := by
      rw [show 4 * ((n : ℝ) + 1) - 3 = 4 * n + 1 by ring]
      exact div_lt_div_of_pos_right (by linarith [hr.1]) hd
    have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith)
      (sub_lt_sub_right hlt (1 / 2))
    linarith

end Split


def rotHomeomorph (p q : ℤ) (κ : C(ℝ, ℝ)) :
    ((Circle × Circle) × Ioo (-1 : ℝ) 1) ≃ₜ ((Circle × Circle) × Ioo (-1 : ℝ) 1) where
  toFun x := ((x.1.1 * Circle.exp (κ x.2) ^ (-Int.gcdB p q),
    x.1.2 * Circle.exp (κ x.2) ^ Int.gcdA p q), x.2)
  invFun x := ((x.1.1 * Circle.exp (-κ x.2) ^ (-Int.gcdB p q),
    x.1.2 * Circle.exp (-κ x.2) ^ Int.gcdA p q), x.2)
  left_inv x := by
    refine Prod.ext (Prod.ext ?_ ?_) rfl <;>
    simp only [mul_assoc, ← mul_zpow, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero,
      one_zpow, mul_one]
  right_inv x := by
    refine Prod.ext (Prod.ext ?_ ?_) rfl <;>
    simp only [mul_assoc, ← mul_zpow, ← Circle.exp_add, neg_add_cancel, Circle.exp_zero,
      one_zpow, mul_one]
  continuous_toFun := by
    have := Circle.exp.continuous
    have := κ.continuous
    fun_prop
  continuous_invFun := by
    have := Circle.exp.continuous
    have := κ.continuous
    fun_prop

def rotFamily (p q : ℤ) (κ : C(ℝ, ℝ)) (t : I) :
    ((Circle × Circle) × Ioo (-1 : ℝ) 1) ≃ₜ ((Circle × Circle) × Ioo (-1 : ℝ) 1) :=
  rotHomeomorph p q ⟨fun h => (t : ℝ) * κ h, continuous_const.mul κ.continuous⟩

theorem isotopic_rotPush (p q : ℤ) (κ : C(ℝ, ℝ))
    (L : FramedLink ((Circle × Circle) × Ioo (-1 : ℝ) 1)) :
    FramedLink.Isotopic L (homeoPush (rotFamily p q κ 1) L) := by
  refine isotopic_homeoPush (rotFamily p q κ) ?_ ?_ L
  · show Continuous fun q' : I × ((Circle × Circle) × Ioo (-1 : ℝ) 1) =>
      ((q'.2.1.1 * Circle.exp ((q'.1 : ℝ) * κ q'.2.2) ^ (-Int.gcdB p q),
        q'.2.1.2 * Circle.exp ((q'.1 : ℝ) * κ q'.2.2) ^ Int.gcdA p q), q'.2.2)
    have := Circle.exp.continuous
    have := κ.continuous
    fun_prop
  · intro x
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · show x.1.1 * Circle.exp (((0 : I) : ℝ) * κ x.2) ^ (-Int.gcdB p q) = x.1.1
      rw [Set.Icc.coe_zero, zero_mul, Circle.exp_zero, one_zpow, mul_one]
    · show x.1.2 * Circle.exp (((0 : I) : ℝ) * κ x.2) ^ Int.gcdA p q = x.1.2
      rw [Set.Icc.coe_zero, zero_mul, Circle.exp_zero, one_zpow, mul_one]


section Affine

variable (o : ManifoldOrientation (SmoothTorus.model.prod 𝓘(ℝ, ℝ))
    ((Circle × Circle) × Ioo (-1 : ℝ) 1))
  (R : Type*) [CommRing R] (A : Rˣ)

def tiltSlope (B : ℝ) : ℝ := 1 / (4 * (2 + |B|))

theorem tiltSlope_pos (B : ℝ) : 0 < tiltSlope B := by
  unfold tiltSlope
  have := abs_nonneg B
  positivity

theorem tiltSlope_mul (B : ℝ) : tiltSlope B * (2 + |B|) = 1 / 4 := by
  unfold tiltSlope
  have : (2 + |B|) ≠ 0 := by have := abs_nonneg B; linarith
  field_simp

def tiltHeight (p q : ℤ) (B : ℝ) : C(Circle × Circle, ℝ) :=
  ⟨fun x => tiltSlope B * arcCoord p q x, continuous_const.mul (arcCoord p q).continuous⟩

theorem tiltHeight_mem (p q : ℤ) (B : ℝ) (x : Circle × Circle) :
    tiltHeight p q B x ∈ Ioo (-1 : ℝ) 1 := by
  have h := arcCoord_mem p q x
  have hl := tiltSlope_pos B
  have hm := tiltSlope_mul B
  have hB := abs_nonneg B
  show tiltSlope B * arcCoord p q x ∈ _
  constructor <;> nlinarith [h.1, h.2]

def flatHeight (p q : ℤ) (A' B : ℝ) : C(Circle × Circle, ℝ) :=
  ⟨fun x => -(tiltSlope B * (arcCoord p q x - B)) / A',
    ((continuous_const.mul ((arcCoord p q).continuous.sub continuous_const)).neg).div_const _⟩

theorem flatHeight_mem (p q : ℤ) (A' B : ℝ) (hA : 1 ≤ A') (x : Circle × Circle) :
    flatHeight p q A' B x ∈ Ioo (-1 : ℝ) 1 := by
  have h := arcCoord_mem p q x
  have hl := tiltSlope_pos B
  have hm := tiltSlope_mul B
  have hB := neg_abs_le B
  have hB' := le_abs_self B
  have hA0 : (0 : ℝ) < A' := by linarith
  have hu : -(tiltSlope B * (arcCoord p q x - B)) ∈ Icc (-(1 / 4) : ℝ) (1 / 4) := by
    constructor <;> nlinarith [h.1, h.2]
  show -(tiltSlope B * (arcCoord p q x - B)) / A' ∈ _
  constructor
  · rw [lt_div_iff₀ hA0]; nlinarith [hu.1]
  · rw [div_lt_one hA0]; linarith [hu.2]

def shearRate (A' B : ℝ) : C(ℝ, ℝ) :=
  ⟨fun h => (A' - 1) / tiltSlope B * h + B, by fun_prop⟩

theorem threeMoves_apply (p q : ℤ) (h : Int.gcd p q = 1) (A' B : ℝ) (hA : 1 ≤ A') (z : Circle)
    {y : ℝ} (hy : y ∈ Icc (-1 / 2 : ℝ) (1 / 2)) (hfy : A' * y + B ∈ Icc (-1 / 2 : ℝ) (1 / 2))
    (P : (Circle × Circle) × Ioo (-1 : ℝ) 1) (hP1 : P.1 = annulusMap p q z (Circle.exp y))
    (hP2 : (P.2 : ℝ) = 0) :
    (heightMap (flatHeight p q A' B) (flatHeight_mem p q A' B hA)
        (rotFamily p q (shearRate A' B) 1
          (heightMap (tiltHeight p q B) (tiltHeight_mem p q B) P))).1 =
      annulusMap p q z (Circle.exp (A' * y + B)) ∧
    ((heightMap (flatHeight p q A' B) (flatHeight_mem p q A' B hA)
        (rotFamily p q (shearRate A' B) 1
          (heightMap (tiltHeight p q B) (tiltHeight_mem p q B) P))).2 : ℝ) = 0 := by
  have hl := (tiltSlope_pos B).ne'
  have hA0 : A' ≠ 0 := by linarith
  have h1 : tiltHeight p q B P.1 = tiltSlope B * y := by
    show tiltSlope B * arcCoord p q P.1 = _
    rw [hP1, arcCoord_annulusMap p q h z hy]
  have hrot : (shearRate A' B) (tiltSlope B * y) = (A' - 1) * y + B := by
    show (A' - 1) / tiltSlope B * (tiltSlope B * y) + B = _
    field_simp
  have hfirst : (rotFamily p q (shearRate A' B) 1
      (heightMap (tiltHeight p q B) (tiltHeight_mem p q B) P)).1 =
        annulusMap p q z (Circle.exp (A' * y + B)) := by
    show ((P.1.1 * Circle.exp (((1 : I) : ℝ) * (shearRate A' B)
        (heightLift (tiltHeight p q B P.1) P.2)) ^ (-Int.gcdB p q),
      P.1.2 * Circle.exp (((1 : I) : ℝ) * (shearRate A' B)
        (heightLift (tiltHeight p q B P.1) P.2)) ^ Int.gcdA p q)) = _
    rw [hP2, heightLift_zero, h1, Set.Icc.coe_one, one_mul, hrot, hP1, annulusMap_mul,
      ← Circle.exp_add]
    congr 2
    ring
  have hsecond : ((rotFamily p q (shearRate A' B) 1
      (heightMap (tiltHeight p q B) (tiltHeight_mem p q B) P)).2 : ℝ) = tiltSlope B * y := by
    show heightLift (tiltHeight p q B P.1) P.2 = _
    rw [hP2, heightLift_zero, h1]
  refine ⟨hfirst, ?_⟩
  show heightLift (flatHeight p q A' B (rotFamily p q (shearRate A' B) 1
      (heightMap (tiltHeight p q B) (tiltHeight_mem p q B) P)).1)
    ((rotFamily p q (shearRate A' B) 1
      (heightMap (tiltHeight p q B) (tiltHeight_mem p q B) P)).2 : ℝ) = 0
  rw [hfirst, hsecond]
  have hf : flatHeight p q A' B (annulusMap p q z (Circle.exp (A' * y + B))) =
      -(tiltSlope B * y) := by
    show -(tiltSlope B * (arcCoord p q (annulusMap p q z (Circle.exp (A' * y + B))) - B)) / A' = _
    rw [arcCoord_annulusMap p q h z hfy]
    field_simp
    ring
  rw [hf, heightLift, add_neg_cancel, zero_div]

theorem of_eq_of_affine (p q : ℤ) (h : Int.gcd p q = 1) (Y : Set ℝ)
    (hY : Y ⊆ Icc (-1 / 2 : ℝ) (1 / 2)) (A' B : ℝ) (hA : 1 ≤ A')
    (hfY : ∀ y ∈ Y, A' * y + B ∈ Icc (-1 / 2 : ℝ) (1 / 2))
    (L L' : FramedLink ((Circle × Circle) × Ioo (-1 : ℝ) 1)) (hL : L.ribbon = flatSet p q Y)
    (hL' : L'.ribbon = flatSet p q ((fun y => A' * y + B) '' Y)) :
    SkeinAlgebra.of _ o R A L = SkeinAlgebra.of _ o R A L' := by
  let L₁ := heightPush (tiltHeight p q B) (tiltHeight_mem p q B) L
  let L₂ := homeoPush (rotFamily p q (shearRate A' B) 1) L₁
  let L₃ := heightPush (flatHeight p q A' B) (flatHeight_mem p q A' B hA) L₂
  have h₃ : L₃.ribbon = L'.ribbon := by
    rw [hL']
    show (heightPush _ _ (homeoPush _ (heightPush _ _ L))).ribbon = _
    rw [heightPush_ribbon, homeoPush_ribbon, heightPush_ribbon, hL]
    ext x
    constructor
    · rintro ⟨_, ⟨_, ⟨P, ⟨z, y, hy, hP1, hP2⟩, rfl⟩, rfl⟩, rfl⟩
      obtain ⟨e1, e2⟩ := threeMoves_apply p q h A' B hA z (hY hy) (hfY y hy) P hP1 hP2
      exact ⟨z, A' * y + B, ⟨y, hy, rfl⟩, e1, e2⟩
    · rintro ⟨z, _, ⟨y, hy, rfl⟩, hx1, hx2⟩
      let P : (Circle × Circle) × Ioo (-1 : ℝ) 1 :=
        (annulusMap p q z (Circle.exp y), ⟨0, by norm_num, by norm_num⟩)
      obtain ⟨e1, e2⟩ := threeMoves_apply p q h A' B hA z (hY hy) (hfY y hy) P rfl rfl
      refine ⟨_, ⟨_, ⟨P, ⟨z, y, hy, rfl, rfl⟩, rfl⟩, rfl⟩, Prod.ext ?_ (Subtype.ext ?_)⟩
      · rw [e1, hx1]
      · rw [e2, hx2]
  have s₁ : SkeinAlgebra.of _ o R A L = SkeinAlgebra.of _ o R A L₁ := by
    rw [SkeinAlgebra.of, SkeinAlgebra.of, Quot.sound (isotopic_heightPush _ _ L)]
  have s₂ : SkeinAlgebra.of _ o R A L₁ = SkeinAlgebra.of _ o R A L₂ := by
    rw [SkeinAlgebra.of, SkeinAlgebra.of, Quot.sound (isotopic_rotPush p q _ L₁)]
  have s₃ : SkeinAlgebra.of _ o R A L₂ = SkeinAlgebra.of _ o R A L₃ := by
    rw [SkeinAlgebra.of, SkeinAlgebra.of, Quot.sound (isotopic_heightPush _ _ L₂)]
  have s₄ : SkeinAlgebra.of _ o R A L₃ = SkeinAlgebra.of _ o R A L' := by
    rw [SkeinAlgebra.of, SkeinAlgebra.of, Quot.sound (isotopic_of_ribbon_eq L₃ L' h₃)]
  rw [s₁, s₂, s₃, s₄]

end Affine


theorem ribbon_restrictLink_cable (p q : ℤ) (h : Int.gcd p q = 1) (m : ℕ) (J : Set ℕ)
    (S : Set ((torusAnnuli p q).blackboard.cable fun _ => m).ι) (hS : ∀ k, k ∈ S ↔ (k.2 : ℕ) ∈ J) :
    (restrictLink ((torusAnnuli p q).blackboard.cable fun _ => m) S).ribbon =
      flatSet p q {y | ∃ j ∈ J, j < m ∧ ∃ t ∈ Icc (1 / 4 : ℝ) (3 / 4),
        y = ((m : ℝ) - 1 + 2 * j + t) / (4 * m - 3) - 1 / 2} := by
  ext x
  constructor
  · rintro ⟨⟨⟨k, j⟩, hj⟩, θ, r, rfl⟩
    refine ⟨θ, _, ⟨j, (hS _).1 hj, j.2, ((1 + 2 * (r : ℝ)) / 4),
      ⟨by linarith [r.2.1], by linarith [r.2.2]⟩, rfl⟩, rfl, ?_⟩
    show (1 / 2 : ℝ) - 1 / 2 = 0
    norm_num
  · rintro ⟨z, _, ⟨j, hjJ, hjm, t, ht, rfl⟩, hx1, hx2⟩
    refine ⟨⟨⟨⟨(), h⟩, ⟨j, hjm⟩⟩, (hS _).2 hjJ⟩, z,
      ⟨(4 * t - 1) / 2, by linarith [ht.1], by linarith [ht.2]⟩, Prod.ext ?_ (Subtype.ext ?_)⟩
    · rw [hx1]
      show annulusMap p q z (Circle.exp ((((m : ℕ) : ℝ) - 1 + 2 * ((j : ℕ) : ℝ) +
        (1 + 2 * ((4 * t - 1) / 2)) / 4) / (4 * ((m : ℕ) : ℝ) - 3) - 1 / 2)) = _
      rw [show (1 + 2 * ((4 * t - 1) / 2)) / 4 = t by ring]
    · rw [hx2]
      show (1 / 2 : ℝ) - 1 / 2 = 0
      norm_num

theorem cableAngle_mem {m j : ℕ} (hjm : j < m) {t : ℝ} (ht : t ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    ((m : ℝ) - 1 + 2 * j + t) / (4 * m - 3) - 1 / 2 ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
  have hj : (j : ℝ) + 1 ≤ m := by exact_mod_cast hjm
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hd : (0 : ℝ) < 4 * m - 3 := by linarith
  obtain ⟨t1, t2⟩ := ht
  constructor
  · have : 0 ≤ ((m : ℝ) - 1 + 2 * j + t) / (4 * m - 3) := div_nonneg (by linarith) hd.le
    linarith
  · have : ((m : ℝ) - 1 + 2 * j + t) / (4 * m - 3) ≤ 1 := (div_le_one hd).2 (by linarith)
    linarith

section Cables

variable (o : ManifoldOrientation (SmoothTorus.model.prod 𝓘(ℝ, ℝ))
    ((Circle × Circle) × Ioo (-1 : ℝ) 1))
  (R : Type*) [CommRing R] (A : Rˣ)

theorem of_eq_one_of_ribbon_eq_empty (L : FramedLink ((Circle × Circle) × Ioo (-1 : ℝ) 1))
    (hL : L.ribbon = ∅) : SkeinAlgebra.of _ o R A L = 1 := by
  have h : stackRel _ o R A (FreeAlgebra.ι R (Quot.mk _ L)) 1 := Or.inr (Or.inl ⟨L, hL, rfl, rfl⟩)
  exact (RingQuot.mkAlgHom_rel R h).trans (map_one _)

theorem of_restrictLink_first (p q : ℤ) (h : Int.gcd p q = 1) (n : ℕ) :
    SkeinAlgebra.of _ o R A (restrictLink ((torusAnnuli p q).blackboard.cable fun _ => n + 1)
      {k | (k.2 : ℕ) = 0}) = SkeinAlgebra.of _ o R A ((torusAnnuli p q).blackboard) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [← of_cable_one_torus o R A ((torusAnnuli p q).blackboard)]
  have e1 := ribbon_restrictLink_cable p q h (n + 1) {0} {k | (k.2 : ℕ) = 0} fun _ => Iff.rfl
  have e2 := ribbon_restrictLink_cable p q h 1 univ univ fun _ => ⟨fun _ => mem_univ _,
    fun _ => mem_univ _⟩
  rw [ribbon_restrictLink_of_forall _ _ fun _ => mem_univ _] at e2
  refine of_eq_of_affine o R A p q h _ ?_ (4 * n + 1) n (by linarith) ?_ _ _ e1 (e2.trans ?_)
  · rintro _ ⟨j, hj, hjm, t, ht, rfl⟩
    exact cableAngle_mem hjm ht
  · rintro _ ⟨j, hj, hjm, t, ht, rfl⟩
    rw [mem_singleton_iff.1 hj]
    have hd : (4 * ((n + 1 : ℕ) : ℝ) - 3) ≠ 0 := by push_cast; linarith
    have key : (4 * (n : ℝ) + 1) * ((((n + 1 : ℕ) : ℝ) - 1 + 2 * ((0 : ℕ) : ℝ) + t) /
        (4 * ((n + 1 : ℕ) : ℝ) - 3) - 1 / 2) + n = t - 1 / 2 := by
      field_simp
      push_cast
      ring
    rw [key]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · congr 1
    ext y
    constructor
    · rintro ⟨j, -, hj1, t, ht, rfl⟩
      obtain rfl : j = 0 := by omega
      refine ⟨(((n + 1 : ℕ) : ℝ) - 1 + 2 * ((0 : ℕ) : ℝ) + t) / (4 * ((n + 1 : ℕ) : ℝ) - 3) - 1 / 2,
        ⟨0, rfl, Nat.succ_pos n, t, ht, rfl⟩, ?_⟩
      have hd : (4 * ((n + 1 : ℕ) : ℝ) - 3) ≠ 0 := by push_cast; linarith
      show (4 * (n : ℝ) + 1) * _ + n = _
      field_simp
      push_cast
      ring
    · rintro ⟨_, ⟨j, hj, hjm, t, ht, rfl⟩, rfl⟩
      rw [mem_singleton_iff.1 hj]
      refine ⟨0, mem_univ _, Nat.zero_lt_one, t, ht, ?_⟩
      have hd : (4 * ((n + 1 : ℕ) : ℝ) - 3) ≠ 0 := by push_cast; linarith
      show (4 * (n : ℝ) + 1) * _ + n = _
      field_simp
      push_cast
      ring

theorem of_restrictLink_rest (p q : ℤ) (h : Int.gcd p q = 1) (n : ℕ) :
    SkeinAlgebra.of _ o R A (restrictLink ((torusAnnuli p q).blackboard.cable fun _ => n + 1)
      {k | (k.2 : ℕ) = 0}ᶜ) =
        SkeinAlgebra.of _ o R A ((torusAnnuli p q).blackboard.cable fun _ => n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [of_cable_zero_torus]
    refine of_eq_one_of_ribbon_eq_empty o R A _ (eq_empty_of_forall_notMem ?_)
    rintro _ ⟨⟨⟨k, j⟩, hj⟩, θ, r, rfl⟩
    have hj2 := j.2
    dsimp only at hj2
    exact hj (show (j : ℕ) = 0 by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (0 : ℝ) < 4 * n - 3 := by linarith
  have hd' : (4 * (n : ℝ) - 3) ≠ 0 := hd.ne'
  have hd1 : (4 * ((n + 1 : ℕ) : ℝ) - 3) ≠ 0 := by push_cast; linarith
  have e1 := ribbon_restrictLink_cable p q h (n + 1) {j | j ≠ 0} {k | (k.2 : ℕ) = 0}ᶜ
    fun _ => Iff.rfl
  have e2 := ribbon_restrictLink_cable p q h n univ univ fun _ => ⟨fun _ => mem_univ _,
    fun _ => mem_univ _⟩
  rw [ribbon_restrictLink_of_forall _ _ fun _ => mem_univ _] at e2
  have hA : (1 : ℝ) ≤ (4 * n + 1) / (4 * n - 3) := (one_le_div hd).2 (by linarith)
  have key (j : ℕ) (t : ℝ) : (4 * (n : ℝ) + 1) / (4 * n - 3) *
      ((((n + 1 : ℕ) : ℝ) - 1 + 2 * ((j + 1 : ℕ) : ℝ) + t) / (4 * ((n + 1 : ℕ) : ℝ) - 3) - 1 / 2) +
        -1 / (4 * n - 3) = ((n : ℝ) - 1 + 2 * (j : ℝ) + t) / (4 * n - 3) - 1 / 2 := by
    field_simp
    push_cast
    ring
  refine of_eq_of_affine o R A p q h _ ?_ ((4 * n + 1) / (4 * n - 3)) (-1 / (4 * n - 3)) hA ?_
    _ _ e1 (e2.trans ?_)
  · rintro _ ⟨j, hj, hjm, t, ht, rfl⟩
    exact cableAngle_mem hjm ht
  · rintro _ ⟨j, hj, hjm, t, ht, rfl⟩
    have hj' : j ≠ 0 := hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [key]
    exact cableAngle_mem (by omega) ht
  · congr 1
    ext y
    constructor
    · rintro ⟨i, -, hin, t, ht, rfl⟩
      exact ⟨_, ⟨i + 1, Nat.succ_ne_zero i, by omega, t, ht, rfl⟩, key i t⟩
    · rintro ⟨_, ⟨j, hj, hjm, t, ht, rfl⟩, rfl⟩
      have hj' : j ≠ 0 := hj
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      exact ⟨i, mem_univ _, by omega, t, ht, key i t⟩

theorem of_cable_eq_pow (p q : ℤ) (h : Int.gcd p q = 1) (n : ℕ) :
    SkeinAlgebra.of _ o R A ((torusAnnuli p q).blackboard.cable fun _ => n) =
      SkeinAlgebra.of _ o R A ((torusAnnuli p q).blackboard) ^ n := by
  induction n
  case zero => rw [of_cable_zero_torus, pow_zero]
  case succ n ih =>
    rw [of_cable_succ_eq_mul, of_restrictLink_first o R A p q h, of_restrictLink_rest o R A p q h,
      ih, pow_succ']

end Cables

end Kauffman.TorusThreadAeval
