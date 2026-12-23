import Canon.RepresentationTheory.Endoscopy.UnramifiedTransfer
import Canon.Lemmas.ComplementaryLemmas.Satake.DiagonalTorus
import Canon.Lemmas.ComplementaryLemmas.Satake.Restriction

namespace UnramifiedTransfer.Sanity

noncomputable section

open ComplementaryLemmas SemidirectProduct

universe u v

section Hecke

open scoped Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (K : Subgroup G)

/-- For `K` compact open the unit `1_K` lies in the spherical Hecke algebra. -/
theorem indicator_one_mem_sphericalHeckeAlgebra (hc : IsCompact (K : Set G))
    (ho : IsOpen (K : Set G)) (Ω : Type*) [CommRing Ω] :
    (K : Set G).indicator 1 ∈ K.sphericalHeckeAlgebra Ω :=
  ⟨⟨HasCompactSupport.intro' hc (K.isClosed_of_isOpen ho) fun _ hx => Set.indicator_of_notMem hx _,
      K, ho, fun g k hk => by
        classical
        rw [Set.indicator_apply, Set.indicator_apply, SetLike.mem_coe, SetLike.mem_coe,
          K.mul_mem_cancel_right hk, Pi.one_apply, Pi.one_apply]⟩,
    fun k hk g => by
      classical
      rw [Set.indicator_apply, Set.indicator_apply, SetLike.mem_coe, SetLike.mem_coe,
        K.mul_mem_cancel_left hk, Pi.one_apply, Pi.one_apply],
    fun k hk g => by
      classical
      rw [Set.indicator_apply, Set.indicator_apply, SetLike.mem_coe, SetLike.mem_coe,
        K.mul_mem_cancel_right hk, Pi.one_apply, Pi.one_apply]⟩

/-- For `K` open the spherical Hecke algebra is closed under convolution. -/
theorem sphericalConvolution_mem_sphericalHeckeAlgebra (ho : IsOpen (K : Set G)) {Ω : Type*}
    [CommRing Ω] {f g : G → Ω} (hf : f ∈ K.sphericalHeckeAlgebra Ω)
    (hg : g ∈ K.sphericalHeckeAlgebra Ω) :
    K.sphericalConvolution f g ∈ K.sphericalHeckeAlgebra Ω := by
  obtain ⟨⟨hfc, -⟩, hfl, hfr⟩ := hf
  obtain ⟨⟨hgc, -⟩, hgl, hgr⟩ := hg
  have right : ∀ k ∈ K, ∀ x, K.sphericalConvolution f g (x * k) = K.sphericalConvolution f g x :=
    fun k hk x => finsum_congr fun y => by rw [← mul_assoc, hgr k hk]
  have left : ∀ k ∈ K, ∀ x, K.sphericalConvolution f g (k * x) = K.sphericalConvolution f g x := by
    intro k hk x
    rw [Subgroup.sphericalConvolution, Subgroup.sphericalConvolution,
      ← finsum_comp_equiv (MulAction.toPerm k : Equiv.Perm (G ⧸ K))]
    refine finsum_congr fun z => ?_
    set w := (k • z : G ⧸ K).out
    have hw : (k * z.out)⁻¹ * w ∈ K := by
      rw [← QuotientGroup.eq, QuotientGroup.out_eq', ← smul_eq_mul, ← MulAction.Quotient.smul_mk,
        QuotientGroup.out_eq']
    have ew : w = k * z.out * ((k * z.out)⁻¹ * w) := (mul_inv_cancel_left _ _).symm
    change f w * g (w⁻¹ * (k * x)) = f z.out * g (z.out⁻¹ * x)
    have e1 : f w = f z.out := by rw [ew, hfr _ hw, hfl k hk]
    have e2 : w⁻¹ * (k * x) = ((k * z.out)⁻¹ * w)⁻¹ * (z.out⁻¹ * x) := by group
    rw [e1, e2, hgl _ (K.inv_mem hw)]
  refine ⟨⟨?_, K, ho, fun x k hk => right k hk x⟩, left, right⟩
  have hsub : Function.support (K.sphericalConvolution f g) ⊆ tsupport f * tsupport g := by
    intro x hx
    obtain ⟨y, hy⟩ : ∃ y : G ⧸ K, f y.out * g (y.out⁻¹ * x) ≠ 0 := by
      by_contra hne
      simp only [not_exists, not_not] at hne
      exact hx (finsum_eq_zero_of_forall_eq_zero hne)
    exact ⟨_, subset_tsupport _ (left_ne_zero_of_mul hy), _,
      subset_tsupport _ (right_ne_zero_of_mul hy), mul_inv_cancel_left _ _⟩
  have hcl : IsClosed (Function.support (K.sphericalConvolution f g)) := by
    refine isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun x hx => ?_)
    refine ⟨(fun y => x⁻¹ * y) ⁻¹' K, fun y hy => ?_,
      ho.preimage (continuous_const.mul continuous_id), ?_⟩
    · have e : y = x * (x⁻¹ * y) := (mul_inv_cancel_left _ _).symm
      rw [Set.mem_compl_iff, Function.notMem_support] at hx ⊢
      rw [e, right _ hy, hx]
    · rw [Set.mem_preimage, inv_mul_cancel]
      exact K.one_mem
  unfold HasCompactSupport tsupport
  rw [hcl.closure_eq]
  exact (hfc.mul hgc).of_isClosed_subset hcl hsub

end Hecke

variable {W : Type u} [Group W]

/-- Two points of the dual torus are conjugate in the sense of `SatakeDatum.IsConjugate` when
`t ⋊ Φ` and `t' ⋊ Φ` are conjugate in `Ĝ ⋊ W` by an element of `Ĝ`.
Catalogue: nt-con-the-l-morphism-n1-n2-and-its-unramified-transfer. -/
theorem isConjugate_iff {Ghat : Type v} [Group Ghat] {ρ : W →* MulAut Ghat} {Φ : W} {G : Type*}
    [Group G] [TopologicalSpace G] {K : Subgroup G} (D : SatakeDatum K (ρ Φ))
    (t t' : Multiplicative D.X →* ℂˣ) : D.IsConjugate t t' ↔ ∃ g : Ghat,
      (inl g * (inl (D.torus t) * inr Φ) * (inl g)⁻¹ : Ghat ⋊[ρ] W) = inl (D.torus t') * inr Φ := by
  refine exists_congr fun g => ⟨fun h => ?_, fun h => ?_⟩
  · refine SemidirectProduct.ext ?_ ?_
    · simp [← h, mul_assoc]
    · simp
  · simpa [mul_assoc] using congrArg SemidirectProduct.left h

variable [TopologicalSpace W] {Hhat Ghat : Type v} [Group Hhat]
  [TopologicalSpace Hhat] [Group Ghat] [TopologicalSpace Ghat] {ρH : W →* MulAut Hhat}
  {ρG : W →* MulAut Ghat} {η : Hhat →* Ghat} {L : LMorphism ρH ρG η} {I : Subgroup W} {Φ : W}
  {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] {KG : Subgroup G}
  {KH : Subgroup H} {DG : SatakeDatum KG (ρG Φ)} {DH : SatakeDatum KH (ρH Φ)}

/-- The transform of `η̃*(f)` at `t ⋊ Φ` is that of `f` at every `t' ⋊ Φ` conjugate to `η̃(t ⋊ Φ)`.
Catalogue: nt-con-the-l-morphism-n1-n2-and-its-unramified-transfer. -/
theorem satake_eq (T : UnramifiedTransfer L I Φ DG DH) (f : KG.sphericalHeckeAlgebra ℂ)
    (t : Multiplicative DH.X →* ℂˣ) (t' : Multiplicative DG.X →* ℂˣ) {g : Ghat}
    (h : (inl g * L.toHom (inl (DH.torus t) * inr Φ) * (inl g)⁻¹ : Ghat ⋊[ρG] W) =
      inl (DG.torus t') * inr Φ) :
    DH.satake (T.toLinearMap f : H → ℂ) t = DG.satake (f : G → ℂ) t' := by
  obtain ⟨t₀, ⟨g₀, h₀⟩, e⟩ := T.exists_satake_eq t
  rw [e f]
  refine T.isDual_G.satake_congr _ f.2 _ _ ((isConjugate_iff DG _ _).2 ⟨g * g₀⁻¹, ?_⟩)
  rw [← h₀, ← h, map_mul, map_inv]
  group

variable [IsTopologicalGroup H]

/-- The L-morphism determines the transfer.
Catalogue: nt-con-the-l-morphism-n1-n2-and-its-unramified-transfer. -/
theorem toLinearMap_unique (T T' : UnramifiedTransfer L I Φ DG DH) :
    T.toLinearMap = T'.toLinearMap := by
  refine LinearMap.ext fun f => Subtype.ext (sub_eq_zero.1 (T.isDual_H.satake_injective _
    (sub_mem (T.toLinearMap f).2 (T'.toLinearMap f).2) fun t => ?_))
  obtain ⟨t', ⟨g, h⟩, e⟩ := T.exists_satake_eq t
  rw [DH.satake_sub t (T.toLinearMap f).2 (T'.toLinearMap f).2, e f, satake_eq T' f t t' h,
    sub_self]

variable [IsTopologicalGroup G]

/-- The transfer sends the unit `1_{K_G}` to the unit `1_{K_H}`.
Catalogue: nt-con-the-l-morphism-n1-n2-and-its-unramified-transfer. -/
theorem map_unit (T : UnramifiedTransfer L I Φ DG DH) :
    (T.toLinearMap ⟨_, indicator_one_mem_sphericalHeckeAlgebra KG DG.isCompact_K DG.isOpen_K ℂ⟩ :
      H → ℂ) = (KH : Set H).indicator 1 := by
  have h := indicator_one_mem_sphericalHeckeAlgebra KH DH.isCompact_K DH.isOpen_K ℂ
  refine sub_eq_zero.1 (T.isDual_H.satake_injective _ (sub_mem (T.toLinearMap _).2 h) fun t => ?_)
  obtain ⟨t', -, e⟩ := T.exists_satake_eq t
  rw [DH.satake_sub t (T.toLinearMap _).2 h, e, DG.satake_indicator, DH.satake_indicator, sub_self]

/-- The transfer is multiplicative for convolution.
Catalogue: nt-con-the-l-morphism-n1-n2-and-its-unramified-transfer. -/
theorem map_sphericalConvolution (T : UnramifiedTransfer L I Φ DG DH)
    (f g : KG.sphericalHeckeAlgebra ℂ) :
    (T.toLinearMap ⟨_, sphericalConvolution_mem_sphericalHeckeAlgebra KG DG.isOpen_K f.2 g.2⟩ :
      H → ℂ) = KH.sphericalConvolution (T.toLinearMap f : H → ℂ) (T.toLinearMap g : H → ℂ) := by
  have h := sphericalConvolution_mem_sphericalHeckeAlgebra KH DH.isOpen_K (T.toLinearMap f).2
    (T.toLinearMap g).2
  refine sub_eq_zero.1 (T.isDual_H.satake_injective _ (sub_mem (T.toLinearMap _).2 h) fun t => ?_)
  obtain ⟨t', -, e⟩ := T.exists_satake_eq t
  rw [DH.satake_sub t (T.toLinearMap _).2 h, e, DG.satake_sphericalConvolution t' f.2 g.2,
    DH.satake_sphericalConvolution t (T.toLinearMap f).2 (T.toLinearMap g).2, e f, e g, sub_self]

/-- The transfer exists if the L-morphism maps the dual torus of `H` to that of `G`, up to
conjugation by `Ĝ`, by the dual `t ↦ t ∘ φ` of a map `φ` of cocharacters times a fixed element `χ`.
Catalogue: nt-con-the-l-morphism-n1-n2-and-its-unramified-transfer. -/
theorem nonempty_of_torus (hG : DG.IsDual) (hH : DH.IsDual)
    (hI : ∀ w ∈ I, ρG w = 1 ∧ ρH w = 1 ∧ L.toHom (inr w) = inr w) (φ : DG.X →+ DH.X)
    (hφ : ∀ μ ∈ DG.A, φ μ ∈ DH.A) (χ : Multiplicative DG.X →* ℂˣ)
    (h : ∀ t, ∃ g : Ghat, (inl g * L.toHom (inl (DH.torus t) * inr Φ) * (inl g)⁻¹ : Ghat ⋊[ρG] W) =
      inl (DG.torus (t.comp (AddMonoidHom.toMultiplicative φ) * χ)) * inr Φ) :
    Nonempty (UnramifiedTransfer L I Φ DG DH) := by
  obtain ⟨T, hT⟩ := SatakeDatum.exists_linearMap_satake_eq (DG := DG) hH φ hφ χ
    fun f hf t t' ht => by
      obtain ⟨x, hx⟩ := (isConjugate_iff DH t t').1 ht
      obtain ⟨g, hg⟩ := h t
      obtain ⟨g', hg'⟩ := h t'
      refine hG.satake_congr f hf _ _ ((isConjugate_iff DG _ _).2 ⟨g' * η x * g⁻¹, ?_⟩)
      rw [← hg, ← hg', ← hx]
      simp only [map_mul, map_inv, L.toHom_inl]
      group
  exact ⟨⟨hG, hH, hI, T, fun t => ⟨_, h t, fun f => hT f t⟩⟩⟩

section GLOne

variable (p : ℕ) [Fact p.Prime] {W : Type} [Group W] [TopologicalSpace W]
  (L : LMorphism (1 : W →* MulAut ℂˣ) (1 : W →* MulAut ℂˣ) (MonoidHom.id ℂˣ)) (I : Subgroup W)
  (Φ : W)

/-- The map `f ↦ (x ↦ z^{v(x)} f(x))` of spherical functions on `ℚ_pˣ`. -/
def twistLinearMap (z : ℂˣ) :
    (padicUnits p).sphericalHeckeAlgebra ℂ →ₗ[ℂ] (padicUnits p).sphericalHeckeAlgebra ℂ where
  toFun f := ⟨fun x => (z ^ (padicOrder p x).toAdd : ℂˣ) * (f : ℚ_[p]ˣ → ℂ) x, by
    have h : ∀ k ∈ padicUnits p, ∀ x, ((z ^ (padicOrder p (x * k)).toAdd : ℂˣ) : ℂ) *
        (f : ℚ_[p]ˣ → ℂ) (x * k) = (z ^ (padicOrder p x).toAdd : ℂˣ) * (f : ℚ_[p]ˣ → ℂ) x :=
      fun k hk x => by rw [map_mul, MonoidHom.mem_ker.1 hk, mul_one, f.2.2.2 k hk]
    exact ⟨⟨f.2.1.1.mul_left, padicUnits p, isOpen_padicUnits p, fun x k hk => h k hk x⟩,
      fun k hk x => by
        show ((z ^ (padicOrder p (k * x)).toAdd : ℂˣ) : ℂ) * (f : ℚ_[p]ˣ → ℂ) (k * x) = _
        rw [mul_comm k x]
        exact h k hk x, h⟩⟩
  map_add' f g := Subtype.ext (funext fun x => mul_add _ _ _)
  map_smul' c f := Subtype.ext (funext fun x => mul_left_comm _ _ _)

/-- For `GL₁(ℚ_p)` and an unramified L-morphism `w ↦ χ(w) ⋊ w` of `ᴸGL₁`, which twists by the
character `x ↦ χ(Φ)^{v(x)}` of `ℚ_pˣ`, the transfer multiplies spherical functions by the character.
Catalogue: nt-con-the-l-morphism-n1-n2-and-its-unramified-transfer. -/
def glOneTransfer (hI : ∀ w ∈ I, L.toHom (inr w) = inr w) :
    UnramifiedTransfer L I Φ (.glOne p) (.glOne p) where
  isDual_G := SatakeDatum.isDual_glOne p
  isDual_H := SatakeDatum.isDual_glOne p
  unramified w hw := ⟨rfl, rfl, hI w hw⟩
  toLinearMap := twistLinearMap p (L.toHom (inr Φ)).left
  exists_satake_eq t := by
    set z := (L.toHom (inr Φ)).left with hz
    have hΦ : L.toHom (inr Φ) = inl z * inr Φ :=
      SemidirectProduct.ext (by simp [hz]) (by simp [L.right_toHom])
    refine ⟨t * zpowersMulHom ℂˣ z, ⟨1, ?_⟩, fun f => ?_⟩
    · have h : L.toHom (inl ((SatakeDatum.glOne p).torus t) * inr Φ) =
          inl ((SatakeDatum.glOne p).torus t * z) * inr Φ := by
        rw [map_mul, L.toHom_inl, hΦ, ← mul_assoc, ← map_mul]
        rfl
      have e : (SatakeDatum.glOne p).torus (t * zpowersMulHom ℂˣ z) =
          (SatakeDatum.glOne p).torus t * z := by
        show t (.ofAdd 1) * z ^ (1 : ℤ) = t (.ofAdd 1) * z
        rw [zpow_one]
      rw [map_one, one_mul, inv_one, mul_one, e]
      exact h
    · refine (SatakeDatum.satake_glOne (twistLinearMap p z f).2 t).trans
        ((finsum_congr fun n => ?_).trans (SatakeDatum.satake_glOne f.2 _).symm)
      have e : (t * zpowersMulHom ℂˣ z) (.ofAdd 1) = t (.ofAdd 1) * z :=
        congrArg (t (.ofAdd 1) * ·) (zpow_one z)
      rw [e, mul_zpow, Units.val_mul]
      show ((z ^ (padicOrder p (padicUniformizer p ^ n)).toAdd : ℂˣ) : ℂ) * _ * _ = _
      rw [padicOrder_zpow, toAdd_ofAdd]
      ring

/-- If `χ(Φ) ≠ 1`, then the identity of the spherical Hecke algebra of `GL₁(ℚ_p)`, which is a unital
homomorphism for convolution, is not the transfer.
Catalogue: nt-con-the-l-morphism-n1-n2-and-its-unramified-transfer. -/
theorem toLinearMap_ne_id (T : UnramifiedTransfer L I Φ (.glOne p) (.glOne p))
    (hz : (L.toHom (inr Φ)).left ≠ 1) : T.toLinearMap ≠ LinearMap.id := by
  intro h
  obtain ⟨f, hf, hsat⟩ := (SatakeDatum.isDual_glOne p).satake_surjective
    (Finsupp.single ⟨1, trivial⟩ 1) fun t t' ⟨g, hg⟩ => by
      have e : g * t (.ofAdd 1) * g⁻¹ = t' (.ofAdd 1) := hg
      rw [Finsupp.sum_single_index (zero_mul _), Finsupp.sum_single_index (zero_mul _), ← e,
        mul_comm g, mul_inv_cancel_right]
  have hsat' : ∀ t, (SatakeDatum.glOne p).satake f t = t (.ofAdd 1) := fun t => by
    rw [hsat, Finsupp.sum_single_index (zero_mul _), one_mul]
  obtain ⟨t', ⟨g, hg⟩, e⟩ := T.exists_satake_eq 1
  have e1 : (1 : Multiplicative ℤ →* ℂˣ) (.ofAdd 1) = t' (.ofAdd 1) := by
    have := e ⟨f, hf⟩
    rw [h] at this
    exact Units.ext (((hsat' 1).symm.trans this).trans (hsat' t'))
  have e2 : g * (L.toHom (inl 1 * inr Φ)).left * g⁻¹ = t' (.ofAdd 1) := by
    have h1 : (SatakeDatum.glOne p).torus 1 = 1 := map_one _
    have h2 := congrArg SemidirectProduct.left hg
    rw [h1] at h2
    simpa [L.right_toHom] using h2
  rw [map_one, one_mul, mul_comm g, mul_inv_cancel_right, ← e1] at e2
  exact hz e2

end GLOne

section GLTwo

open Matrix PadicMatrices SatakeDatum

variable (p : ℕ) [Fact p.Prime] {W : Type} [Group W] [TopologicalSpace W]
  (L : LMorphism (1 : W →* MulAut (ℂˣ × ℂˣ)) (1 : W →* MulAut (GL (Fin 2) ℂ)) diagTwo)
  (I : Subgroup W) (Φ : W)

/-- An L-morphism from the torus to `GL₂` that extends the inclusion of the diagonal matrices has
diagonal values at Frobenius.
Catalogue: nt-con-the-l-morphism-n1-n2-and-its-unramified-transfer. -/
theorem exists_toHom_eq : ∃ z : ℂˣ × ℂˣ, L.toHom (inr Φ) = inl (diagTwo z) * inr Φ := by
  set c := (L.toHom (inr Φ)).left with hc
  have hx (x : ℂˣ × ℂˣ) : diagTwo x * c = c * diagTwo x := by
    have h : (inl x * inr Φ : (ℂˣ × ℂˣ) ⋊[(1 : W →* MulAut (ℂˣ × ℂˣ))] W) = inr Φ * inl x :=
      SemidirectProduct.ext (by simp) (by simp)
    have h' := congrArg SemidirectProduct.left (congrArg L.toHom h)
    simpa [L.toHom_inl] using h'
  have h := congrArg Units.val (hx (Units.mk0 2 two_ne_zero, 1))
  have h01 : c.val 0 1 = 0 := by
    have := congrFun (congrFun h 0) 1
    simp [diagTwo, mul_apply, Fin.sum_univ_two] at this
    linear_combination this
  have h10 : c.val 1 0 = 0 := by
    have := congrFun (congrFun h 1) 0
    simp [diagTwo, mul_apply, Fin.sum_univ_two] at this
    linear_combination -this
  have hd := GeneralLinearGroup.det_ne_zero c
  rw [det_fin_two, h01, zero_mul, sub_zero, mul_ne_zero_iff] at hd
  refine ⟨(Units.mk0 _ hd.1, Units.mk0 _ hd.2), SemidirectProduct.ext ?_ (by simp [L.right_toHom])⟩
  refine Units.ext (Matrix.ext fun i j => ?_)
  fin_cases i <;> fin_cases j <;> simp [diagTwo, h01, h10, ← hc]

/-- An L-morphism from the torus to `GL₂` multiplies the dual torus by its value at Frobenius.
Catalogue: nt-con-the-l-morphism-n1-n2-and-its-unramified-transfer. -/
theorem toHom_torus {z : ℂˣ × ℂˣ} (hz : L.toHom (inr Φ) = inl (diagTwo z) * inr Φ)
    (t : Multiplicative (ℤ × ℤ) →* ℂˣ) : L.toHom (inl ((glOneSq p).torus t) * inr Φ) =
      inl ((glTwo p).torus (t * characterEquiv.symm z)) * inr Φ := by
  have e : (glTwo p).torus (t * characterEquiv.symm z) = diagTwo (characterEquiv t * z) :=
    congrArg diagTwo ((map_mul characterEquiv _ _).trans
      (congrArg (_ * ·) (characterEquiv.apply_symm_apply z)))
  rw [map_mul, L.toHom_inl, hz, ← mul_assoc, ← map_mul, ← map_mul, e]
  rfl

/-- The transfer from `GL₂(ℚ_p)` to its diagonal torus exists for every unramified L-morphism that
extends the inclusion of the diagonal matrices in `GL₂(ℂ)`.
Catalogue: nt-con-the-l-morphism-n1-n2-and-its-unramified-transfer. -/
theorem nonempty_glTwo (hI : ∀ w ∈ I, L.toHom (inr w) = inr w) :
    Nonempty (UnramifiedTransfer L I Φ (.glTwo p) (.glOneSq p)) := by
  obtain ⟨z, hz⟩ := exists_toHom_eq L Φ
  refine nonempty_of_torus (isDual_glTwo p) (isDual_glOneSq p) (fun w hw => ⟨rfl, rfl, hI w hw⟩)
    (AddMonoidHom.id (ℤ × ℤ)) (fun _ _ => trivial) (characterEquiv.symm z) fun t => ⟨1, ?_⟩
  rw [map_one, one_mul, inv_one, mul_one]
  exact toHom_torus p L Φ hz t

/-- The transfer of the double coset of `diag(1, p)` is `√p` times the sum of the cosets of `(p, 1)`
and `(1, p)`, with the entries of the value of the L-morphism at Frobenius as coefficients.
Catalogue: nt-con-the-l-morphism-n1-n2-and-its-unramified-transfer. -/
theorem apply_doubleCosetFunction (T : UnramifiedTransfer L I Φ (.glTwo p) (.glOneSq p))
    {z : ℂˣ × ℂˣ} (hz : L.toHom (inr Φ) = inl (diagTwo z) * inr Φ) (i j : ℤ) :
    (T.toLinearMap ⟨_, doubleCosetFunction_mem p (weight 0 1)⟩ : ℚ_[p]ˣ × ℚ_[p]ˣ → ℂ)
      (padicUniformizer p ^ i, padicUniformizer p ^ j) =
        Real.sqrt p * ((if (i, j) = (1, 0) then (z.1 : ℂ) else 0) +
          if (i, j) = (0, 1) then (z.2 : ℂ) else 0) := by
  refine (apply_of_satake_glOneSq (T.toLinearMap _).2 (c := .single (1, 0) (Real.sqrt p * z.1 : ℂ) +
    .single (0, 1) (Real.sqrt p * z.2 : ℂ)) (fun t => ?_) i j).trans ?_
  · refine (satake_eq T _ t (t * characterEquiv.symm z) (g := 1) ?_).trans
      ((satake_doubleCosetFunction p _).trans ?_)
    · rw [map_one, one_mul, inv_one, mul_one]
      exact toHom_torus p L Φ hz t
    · have h := characterEquiv.apply_symm_apply z
      rw [Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _,
        Finsupp.sum_single_index (zero_mul _), Finsupp.sum_single_index (zero_mul _),
        MonoidHom.mul_apply, MonoidHom.mul_apply,
        show characterEquiv.symm z (.ofAdd (1, 0)) = z.1 from congrArg Prod.fst h,
        show characterEquiv.symm z (.ofAdd (0, 1)) = z.2 from congrArg Prod.snd h, Units.val_mul,
        Units.val_mul]
      ring
  · rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
    simp only [mul_add, mul_ite, mul_zero, @eq_comm _ (i, j)]

end GLTwo

end

end UnramifiedTransfer.Sanity
