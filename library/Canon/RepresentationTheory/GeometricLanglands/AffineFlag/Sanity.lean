import Canon.RepresentationTheory.GeometricLanglands.AffineFlag
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Canon.Models.TameExtension

noncomputable section

open WithConv HopfAlgebra AlgebraicGeometry

namespace AffineFlagSanity

variable (k : Type*) [CommRing k] (H : Type*) [CommRing H] [HopfAlgebra k H]

/-- `G(O) → G(K)` is injective. -/
theorem toLoopGroup_injective (R : Type*) [CommRing R] [Algebra k R] :
    Function.Injective (ArcGroup.toLoopGroup k H R) := by
  intro g h hgh
  refine Units.ext (WithConv.ofConv_injective (AlgHom.ext fun x => ?_))
  have := congrArg
    (fun u : LoopGroup k H R => (u : WithConv (H →ₐ[k] LaurentSeries R)).ofConv x) hgh
  exact HahnSeries.ofPowerSeries_injective (Γ := ℤ) this

/-- The image of the trivial subgroup scheme `Spec k → G` is the trivial subgroup of `G(R)`. -/
theorem range_comap_counit (R : Type*) [CommRing R] [Algebra k R] :
    (Points.comap k (Bialgebra.counitBialgHom k H) R).range = ⊥ := by
  refine eq_bot_iff.mpr fun x ⟨y, hy⟩ => ?_
  have : y = 1 := Units.ext (WithConv.ofConv_injective (Subsingleton.elim _ _))
  rw [← hy, this, map_one]
  exact Subgroup.one_mem _

/-- Degenerate case `B = G`: the Iwahori subgroup is all of `G(R[[t]])`. -/
theorem iwahoriSubgroup_id (R : Type*) [CommRing R] [Algebra k R] :
    iwahoriSubgroup k H (BialgHom.id k H) R = ⊤ :=
  eq_top_iff.mpr fun g _ => ⟨ArcGroup.evalZero k H R g, rfl⟩

/-- Degenerate case `B = 1`: the Iwahori subgroup is the first congruence subgroup
`ker (G(R[[t]]) → G(R))`. -/
theorem iwahoriSubgroup_counit (R : Type*) [CommRing R] [Algebra k R] :
    iwahoriSubgroup k H (Bialgebra.counitBialgHom k H) R = (ArcGroup.evalZero k H R).ker := by
  ext g
  rw [iwahoriSubgroup, Subgroup.mem_comap, range_comap_counit, Subgroup.mem_bot,
    MonoidHom.mem_ker]

/-- Agreement: at `R = k`, evaluation at `t = 0` is the reduction map of the affine
Grassmannian module. -/
theorem evalZero_eq_reduction : ArcGroup.evalZero k H k = ArcGroup.reduction k H := rfl

/-- Agreement: at `R = k`, the affine flag variety of `B` is the partial affine flag variety of
`B(k)`. -/
theorem affineFlag_eq_partialAffineFlag {HB : Type*} [CommRing HB] [HopfAlgebra k HB]
    (q : H →ₐc[k] HB) :
    AffineFlag k H q k = PartialAffineFlag k H (Points.comap k q k).range := rfl

/-- Degenerate case `B = G`: the affine flag variety is the affine Grassmannian. -/
theorem affineFlag_id (R : Type*) [CommRing R] [Algebra k R] :
    Nonempty (AffineFlag k H (BialgHom.id k H) R ≃ AffineGrassmannian k H R) :=
  ⟨Subgroup.quotientEquivOfEq (by rw [iwahoriSubgroup_id, ← MonoidHom.range_eq_map])⟩

section Gm

variable {k}

/-- The point of `𝔾_m(R)` given by a unit `u` (`T ↦ u`). -/
def gmPoint {R : Type*} [CommRing R] [Algebra k R] (u : Rˣ) : Points k (LaurentPolynomial k) R :=
  Points.ofAlgHom k _ (AddMonoidAlgebra.lift k R ℤ ((Units.coeHom R).comp (zpowersHom Rˣ u)))

/-- The constant point `c ∈ 𝔾_m(k) ⊆ 𝔾_m(k[[t]])`. -/
def constPoint (c : kˣ) : ArcGroup k (LaurentPolynomial k) k :=
  pointsMap k _ (Algebra.ofId k (PowerSeries k)) (gmPoint c)

/-- Non-instance: for `B = 1` in `𝔾_m`, a constant `c ≠ 1` is not in the Iwahori subgroup. -/
theorem constPoint_not_mem (c : kˣ) (hc : c ≠ 1) :
    constPoint c ∉ iwahoriSubgroup k (LaurentPolynomial k) (Bialgebra.counitBialgHom k _) k := by
  intro h
  rw [iwahoriSubgroup_counit, MonoidHom.mem_ker] at h
  have hT := congrArg (fun u : Points k (LaurentPolynomial k) k =>
    (u : WithConv (LaurentPolynomial k →ₐ[k] k)).ofConv (LaurentPolynomial.T 1)) h
  change PowerSeries.constantCoeff (PowerSeries.C ((AddMonoidAlgebra.lift k k ℤ
      ((Units.coeHom k).comp (zpowersHom kˣ c))) (LaurentPolynomial.T 1))) =
    algebraMap k k (Coalgebra.counit (LaurentPolynomial.T 1 : LaurentPolynomial k)) at hT
  rw [PowerSeries.constantCoeff_C, LaurentPolynomial.T, AddMonoidAlgebra.lift_single,
    AddMonoidAlgebra.counit_single] at hT
  exact hc (Units.ext (by simpa using hT))

/-- Non-instance: for `B = 1` in `𝔾_m`, a constant `c ≠ 1` gives a point of `Fl(k)` other than
the base point (in `Gr` the two agree). -/
theorem affineFlag_constPoint_ne (c : kˣ) (hc : c ≠ 1) :
    (QuotientGroup.mk (ArcGroup.toLoopGroup k _ k (constPoint c)) :
        AffineFlag k (LaurentPolynomial k) (Bialgebra.counitBialgHom k _) k) ≠
      QuotientGroup.mk 1 := by
  intro h
  obtain ⟨g, hg, hge⟩ := Subgroup.mem_map.mp (QuotientGroup.eq.mp h)
  rw [mul_one, ← map_inv] at hge
  rw [toLoopGroup_injective k _ k hge] at hg
  exact constPoint_not_mem c hc (inv_mem_iff.mp hg)

end Gm

section Extension

variable {k H}

/-- The trivial central extension `kˣ × G(k((t)))`; the degenerate case (split:
`trivialExtension_retraction`). -/
def trivialExtension : LoopGroup.CentralExtension k H (kˣ × LoopGroup k H k) where
  proj := MonoidHom.snd _ _
  proj_surjective g := ⟨(1, g), rfl⟩
  central := MonoidHom.inl _ _
  central_injective _ _ h := congrArg Prod.fst h
  range_central := by
    ext ⟨a, b⟩
    simp only [MonoidHom.mem_range, MonoidHom.inl_apply, MonoidHom.mem_ker, MonoidHom.coe_snd]
    exact ⟨fun ⟨_, hz⟩ => (congrArg Prod.snd hz).symm, fun hb => ⟨a, by rw [hb]⟩⟩
  central_mem_center z := Subgroup.mem_center_iff.mpr fun g => Prod.ext (mul_comm _ _) (by simp)
  splitting := (MonoidHom.inr _ _).comp (ArcGroup.toLoopGroup k H k)
  proj_comp_splitting := MonoidHom.ext fun _ => rfl

/-- Non-vacuity: central extensions of `G(k((t)))` split over `G(k[[t]])` exist. (Witness: the
degenerate `trivialExtension`; the nondegenerate term is `tameExtension`.) -/
theorem nonempty_centralExtension :
    Nonempty (LoopGroup.CentralExtension k H (kˣ × LoopGroup k H k)) :=
  ⟨trivialExtension⟩

variable {E : Type*} [Group E] (ext : LoopGroup.CentralExtension k H E)
  {HB : Type*} [CommRing HB] [HopfAlgebra k HB] {HN : Type*} [CommRing HN] [HopfAlgebra k HN]
  (qN : H →ₐc[k] HN) (qB : H →ₐc[k] HB)

/-- The kernel of `G(K)♮ → G(K)` is central. -/
theorem ker_proj_le_center : ext.proj.ker ≤ Subgroup.center E := by
  rw [← ext.range_central]
  rintro _ ⟨z, rfl⟩
  exact ext.central_mem_center z

/-- The central `G_m` lies in `B†`. -/
theorem central_mem_extendedIwahori (z : kˣ) : ext.central z ∈ ext.extendedIwahori qB := by
  have : ext.central z ∈ ext.proj.ker := ext.range_central ▸ ⟨z, rfl⟩
  rw [LoopGroup.CentralExtension.extendedIwahori, Subgroup.mem_comap, (MonoidHom.mem_ker).mp this]
  exact Subgroup.one_mem _

/-- The lift `s(N+)` meets the central `G_m` trivially. -/
theorem liftedUnipotent_inf_range_central : ext.liftedUnipotent qN ⊓ ext.central.range = ⊥ := by
  refine eq_bot_iff.mpr fun x ⟨⟨m, _, hm⟩, hx⟩ => ?_
  have hx' : ext.proj x = 1 := (MonoidHom.mem_ker).mp (ext.range_central ▸ hx)
  rw [← hm, ← MonoidHom.comp_apply, ext.proj_comp_splitting] at hx'
  rw [Subgroup.mem_bot, ← hm, toLoopGroup_injective k H k (hx'.trans (map_one _).symm), map_one]

/-- If `N(k) ⊆ B(k)` then `s(N+) ⊆ B†`. -/
theorem liftedUnipotent_le_extendedIwahori
    (hNB : (Points.comap k qN k).range ≤ (Points.comap k qB k).range) :
    ext.liftedUnipotent qN ≤ ext.extendedIwahori qB := by
  rintro _ ⟨m, hm, rfl⟩
  rw [LoopGroup.CentralExtension.extendedIwahori, Subgroup.mem_comap, ← MonoidHom.comp_apply,
    ext.proj_comp_splitting]
  exact Subgroup.mem_map_of_mem _ (Subgroup.comap_mono hNB hm)

/-- If `N(k) ⊆ B(k)` then `π(s(N+))` fixes the base point of `X = G(K)/B+` (the hypothesis of
`p : X† → X`). -/
theorem proj_liftedUnipotent_mk
    (hNB : (Points.comap k qN k).range ≤ (Points.comap k qB k).range) :
    ∀ n ∈ ext.liftedUnipotent qN,
      (QuotientGroup.mk (ext.proj n) : AffineFlag k H qB k) = QuotientGroup.mk 1 := by
  rintro _ ⟨m, hm, rfl⟩
  refine QuotientGroup.eq.mpr ?_
  rw [mul_one, ← MonoidHom.comp_apply, ext.proj_comp_splitting]
  exact inv_mem (Subgroup.mem_map_of_mem _ (Subgroup.comap_mono hNB hm))

/-- If `B(k)` normalises `N(k)` then `s(N+)` is normal in `B†`. -/
theorem liftedUnipotent_normal
    (hnorm : (Points.comap k qB k).range ≤
      Subgroup.normalizer ((Points.comap k qN k).range : Set (Points k H k))) :
    ((ext.liftedUnipotent qN).subgroupOf (ext.extendedIwahori qB)).Normal := by
  constructor
  rintro ⟨n, _⟩ hn ⟨g, hg⟩
  rw [Subgroup.mem_subgroupOf] at hn ⊢
  obtain ⟨m, hm, rfl⟩ := hn
  obtain ⟨b, hb, hgb⟩ := Subgroup.mem_map.mp hg
  have hw : g * (ext.splitting b)⁻¹ ∈ ext.central.range := by
    rw [ext.range_central, MonoidHom.mem_ker, map_mul, map_inv, ← MonoidHom.comp_apply,
      ext.proj_comp_splitting, hgb, mul_inv_cancel]
  obtain ⟨z, hz⟩ := hw
  have hg' : g = ext.central z * ext.splitting b := by rw [hz, inv_mul_cancel_right]
  have hc : ∀ Y, ext.central z * Y * (ext.central z)⁻¹ = Y := fun Y => by
    rw [← Subgroup.mem_center_iff.mp (ext.central_mem_center z) Y, mul_inv_cancel_right]
  refine ⟨b * m * b⁻¹, ?_, ?_⟩
  · change ArcGroup.evalZero k H k (b * m * b⁻¹) ∈ (Points.comap k qN k).range
    rw [map_mul, map_mul, map_inv]
    exact (Subgroup.mem_normalizer_iff.mp (hnorm hb) _).mp hm
  · simp only [Subgroup.coe_mul, Subgroup.coe_inv, hg', map_mul, map_inv, mul_inv_rev]
    rw [← hc (ext.splitting b * ext.splitting m * (ext.splitting b)⁻¹)]
    simp only [mul_assoc]

/-- The central `G_m` injects into `H♮ = B†/N+` (so `H♮` is not `H = B+/N+`). -/
theorem central_injective_extendedCartan :
    Function.Injective fun z : kˣ =>
      (QuotientGroup.mk ⟨ext.central z, central_mem_extendedIwahori ext qB z⟩ :
        ext.ExtendedCartan qN qB) := by
  intro z w h
  have h' := Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp h)
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, ← map_inv, ← map_mul] at h'
  have : ext.central (z⁻¹ * w) ∈ ext.liftedUnipotent qN ⊓ ext.central.range := ⟨h', z⁻¹ * w, rfl⟩
  rw [liftedUnipotent_inf_range_central, Subgroup.mem_bot, ← map_one ext.central] at this
  exact (inv_mul_eq_one.mp (ext.central_injective this))

/-- `p : X† → X` is surjective. -/
theorem proj_surjective
    (h : ∀ n ∈ ext.liftedUnipotent qN,
      (QuotientGroup.mk (ext.proj n) : AffineFlag k H qB k) = QuotientGroup.mk 1) :
    Function.Surjective (LoopGroup.CentralExtension.XDagger.proj ext qN qB h) := by
  intro x
  induction x using QuotientGroup.induction_on with
  | H g =>
  obtain ⟨e, rfl⟩ := ext.proj_surjective g
  exact ⟨QuotientGroup.mk e, rfl⟩

variable [Fact (ext.liftedUnipotent qN ≤ ext.extendedIwahori qB)]
  [((ext.liftedUnipotent qN).subgroupOf (ext.extendedIwahori qB)).Normal]

/-- `H♮` acts freely on `X†`. -/
theorem eq_one_of_smul_eq (h : ext.ExtendedCartan qN qB) (x : ext.XDagger qN) (hx : h • x = x) :
    h = 1 := by
  induction h using QuotientGroup.induction_on with
  | H b =>
  induction x using QuotientGroup.induction_on with
  | H e =>
  change (QuotientGroup.mk (e * (b : E)⁻¹) : ext.XDagger qN) = QuotientGroup.mk e at hx
  have hb := QuotientGroup.eq.mp hx
  simp only [mul_inv_rev, inv_inv, inv_mul_cancel_right] at hb
  exact (QuotientGroup.eq_one_iff b).mpr (Subgroup.mem_subgroupOf.mpr hb)

/-- The `H♮`-action on `X†` commutes with the left `G(K)♮`-action. -/
theorem smul_comm (g : E) (a : ext.ExtendedCartan qN qB) (x : ext.XDagger qN) :
    g • a • x = a • g • x := by
  induction a using QuotientGroup.induction_on with
  | H b =>
  induction x using QuotientGroup.induction_on with
  | H e =>
  change (QuotientGroup.mk (g * (e * (b : E)⁻¹)) : ext.XDagger qN) =
    QuotientGroup.mk (g * e * (b : E)⁻¹)
  rw [mul_assoc]

variable (h : ∀ n ∈ ext.liftedUnipotent qN,
  (QuotientGroup.mk (ext.proj n) : AffineFlag k H qB k) = QuotientGroup.mk 1)

/-- `H♮` acts along the fibres of `p`: `p (h • x) = p x`. -/
theorem proj_smul (a : ext.ExtendedCartan qN qB) (x : ext.XDagger qN) :
    LoopGroup.CentralExtension.XDagger.proj ext qN qB h (a • x) =
      LoopGroup.CentralExtension.XDagger.proj ext qN qB h x := by
  induction a using QuotientGroup.induction_on with
  | H b =>
  induction x using QuotientGroup.induction_on with
  | H e =>
  change (QuotientGroup.mk (ext.proj (e * (b : E)⁻¹)) : AffineFlag k H qB k) =
    QuotientGroup.mk (ext.proj e)
  refine QuotientGroup.eq.mpr ?_
  simp only [map_mul, map_inv, mul_inv_rev, inv_inv, inv_mul_cancel_right]
  exact b.2

/-- The `H♮`-orbits on `X†` are the fibres of `p : X† → X`. -/
theorem proj_eq_iff (x y : ext.XDagger qN) :
    LoopGroup.CentralExtension.XDagger.proj ext qN qB h x =
        LoopGroup.CentralExtension.XDagger.proj ext qN qB h y ↔
      ∃ a : ext.ExtendedCartan qN qB, a • x = y := by
  induction x using QuotientGroup.induction_on with
  | H e =>
  induction y using QuotientGroup.induction_on with
  | H e' =>
  constructor
  · intro hp
    change (QuotientGroup.mk (ext.proj e) : AffineFlag k H qB k) = QuotientGroup.mk (ext.proj e')
      at hp
    have hm : e⁻¹ * e' ∈ ext.extendedIwahori qB := by
      rw [LoopGroup.CentralExtension.extendedIwahori, Subgroup.mem_comap, map_mul, map_inv]
      exact QuotientGroup.eq.mp hp
    refine ⟨QuotientGroup.mk ⟨(e⁻¹ * e')⁻¹, inv_mem hm⟩, ?_⟩
    change (QuotientGroup.mk (e * ((e⁻¹ * e')⁻¹)⁻¹) : ext.XDagger qN) = QuotientGroup.mk e'
    rw [inv_inv, mul_inv_cancel_left]
  · rintro ⟨a, ha⟩
    rw [← ha]
    exact (AffineFlagSanity.proj_smul ext qN qB h a _).symm

end Extension

end AffineFlagSanity

namespace AffineFlagSanity

section TameExtension

open TameExtensionModel TameExtensionModel.TwistedProd

variable {k : Type*} [CommRing k] {H : Type*} [CommRing H] [HopfAlgebra k H]
  {E : Type*} [Group E] {HB : Type*} [CommRing HB] [HopfAlgebra k HB]

/-- In a central extension split over `G(O)`, `s(b) z` lies in `B†` for `b ∈ B+`. -/
theorem splitting_mul_central_mem (ext : LoopGroup.CentralExtension k H E) (qB : H →ₐc[k] HB)
    (b : ↥(iwahoriSubgroup k H qB k)) (z : kˣ) :
    ext.splitting b * ext.central z ∈ ext.extendedIwahori qB := by
  rw [LoopGroup.CentralExtension.extendedIwahori, Subgroup.mem_comap, map_mul,
    ← MonoidHom.comp_apply, ext.proj_comp_splitting,
    (MonoidHom.mem_ker).mp (ext.range_central ▸ ⟨z, rfl⟩ : ext.central z ∈ ext.proj.ker),
    mul_one]
  exact Subgroup.mem_map_of_mem _ b.2

/-- The homomorphism `B+ × G_m → B†`, `(b, z) ↦ s(b) z`, of a central extension split over
`G(O)` (a homomorphism because `G_m` is central). -/
def iwahoriProdHom (ext : LoopGroup.CentralExtension k H E) (qB : H →ₐc[k] HB) :
    ↥(iwahoriSubgroup k H qB k) × kˣ →* ↥(ext.extendedIwahori qB) where
  toFun p := ⟨ext.splitting p.1 * ext.central p.2, splitting_mul_central_mem ext qB p.1 p.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' p q := Subtype.ext (by
    change ext.splitting (p.1 * q.1) * ext.central (p.2 * q.2) =
      ext.splitting p.1 * ext.central p.2 * (ext.splitting q.1 * ext.central q.2)
    have hc := (Subgroup.mem_center_iff.mp (ext.central_mem_center p.2)) (ext.splitting q.1)
    simp only [map_mul, mul_assoc]
    rw [← mul_assoc (ext.splitting q.1), hc, mul_assoc])

/-- `(b, z) ↦ s(b) z` is a bijection `B+ × G_m → B†`. -/
theorem iwahoriProdHom_bijective (ext : LoopGroup.CentralExtension k H E)
    (qB : H →ₐc[k] HB) : Function.Bijective (iwahoriProdHom ext qB) := by
  constructor
  · refine (injective_iff_map_eq_one _).mpr fun ⟨⟨b, hb⟩, z⟩ h => ?_
    have h' : ext.splitting b * ext.central z = 1 := congrArg Subtype.val h
    have hp := congrArg ext.proj h'
    rw [map_mul, ← MonoidHom.comp_apply, ext.proj_comp_splitting,
      (MonoidHom.mem_ker).mp (ext.range_central ▸ ⟨z, rfl⟩ : ext.central z ∈ ext.proj.ker),
      mul_one, map_one, ← map_one (ArcGroup.toLoopGroup k H k)] at hp
    have hb1 : b = 1 := toLoopGroup_injective k H k hp
    subst hb1
    rw [map_one, one_mul, ← map_one ext.central] at h'
    rw [ext.central_injective h']
    rfl
  · rintro ⟨x, hx⟩
    obtain ⟨b, hb, hbx⟩ := Subgroup.mem_map.mp (Subgroup.mem_comap.mp hx)
    have hw : (ext.splitting b)⁻¹ * x ∈ ext.central.range := by
      rw [ext.range_central, MonoidHom.mem_ker, map_mul, map_inv, ← MonoidHom.comp_apply,
        ext.proj_comp_splitting, hbx, inv_mul_cancel]
    obtain ⟨z, hz⟩ := hw
    refine ⟨(⟨b, hb⟩, z), Subtype.ext ?_⟩
    change ext.splitting b * ext.central z = x
    rw [hz, mul_inv_cancel_left]

/-- Beilinson–Drinfeld's isomorphism `B+ × G_m ≅ B†` given by the splitting `s`. -/
def iwahoriProdEquiv (ext : LoopGroup.CentralExtension k H E) (qB : H →ₐc[k] HB) :
    ↥(iwahoriSubgroup k H qB k) × kˣ ≃* ↥(ext.extendedIwahori qB) :=
  MulEquiv.ofBijective _ (iwahoriProdHom_bijective ext qB)

/-- Edge case `N = B` of the domain as we read it (`qN = qB`): every class of `H♮ = B†/s(B+)` is that of
a central `z ∈ kˣ`, so `H♮` is the image of `kˣ`, not `H × G_m`. -/
theorem extendedCartan_self_central (ext : LoopGroup.CentralExtension k H E) (qB : H →ₐc[k] HB)
    (a : ext.ExtendedCartan qB qB) :
    ∃ z : kˣ, a = QuotientGroup.mk
      ⟨ext.central z, AffineFlagSanity.central_mem_extendedIwahori ext qB z⟩ := by
  induction a using QuotientGroup.induction_on with
  | H b =>
  obtain ⟨⟨c, z⟩, hcz⟩ := (AffineFlagSanity.iwahoriProdHom_bijective ext qB).2 b
  refine ⟨z, QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mpr ?_)⟩
  rw [← hcz]
  refine ⟨c⁻¹, Subgroup.comap_mono le_rfl (inv_mem c.2), ?_⟩
  change ext.splitting (c : _)⁻¹ =
    (ext.splitting (c : _) * ext.central z)⁻¹ * ext.central z
  rw [mul_inv_rev, mul_assoc,
    (Subgroup.mem_center_iff.mp (ext.central_mem_center z) (ext.splitting (c : _))⁻¹),
    inv_mul_cancel_left, map_inv]

/-- The tame central extension `1 → ℚˣ → ℚˣ ×_c ℚ((t))ˣ → ℚ((t))ˣ → 1` of the loop group of
`G = 𝔾_m` at `k = ℚ`: the product is `(a, f)(b, g) = (a b lc(f)^{ord g}, f g)` with `lc` the
leading coefficient and `ord` the `t`-adic order of `f(T)`, the projection is `(a, f) ↦ f`, the
central `ℚˣ` is `z ↦ (z, 1)`, and the splitting over `𝔾_m(ℚ[[t]])` is `g ↦ (1, g)`.
Proved here: the lifts of `2` and `t` have commutator the central `2`
(`TameExtensionModel.lift_two_mul_lift_t`). Not proved here: the commutator pairing is
`lc(f)^{ord g} / lc(g)^{ord f}`, the tame symbol without its sign (no group commutator carries
the sign: `[t, t] = 1` but `{t, t} = -1`); whether this is the Tate extension of `ℚ((t))ˣ` is
not decided here.
The structure's source (beilinson-drinfeld-hitchin, §7.15.1, p. 360) takes `G` simple and simply
connected over `ℂ`; this extension of the torus `𝔾_m` over `ℚ` is not given there. This is not
BD's extension: BD use the adjoint action on `g(K)`, which is trivial for a torus; BD's
uniqueness of `s` also fails here (`g ↦ (g(0), g)` is a second splitting; argued, not
formalized). The footnote there names no group and no cocycle.
Here `N = 1` and `B = G`; BD's Tate extension for simple `G` is not constructed.
The `Group` on `TameExt` is scoped: `open TameExtensionModel.TwistedProd` before restating this
type. -/
def tameExtension : LoopGroup.CentralExtension ℚ (LaurentPolynomial ℚ) TameExt where
  proj := projHom
  proj_surjective := projHom_surjective
  central := centralHom
  central_injective := centralHom_injective
  range_central := range_centralHom
  central_mem_center := centralHom_mem_center
  splitting := splittingHom
  proj_comp_splitting := projHom_comp_splittingHom

/-- Identification: the projection of `tameExtension` forgets the central coordinate. -/
theorem tameExtension_proj_apply (x : TameExt) : tameExtension.proj x = x.snd := rfl

/-- Identification: the central `ℚˣ` of `tameExtension` is `z ↦ (z, 1)`. -/
theorem tameExtension_central_apply (z : ℚˣ) : tameExtension.central z = ⟨z, 1⟩ := rfl

/-- Identification: the splitting of `tameExtension` is `g ↦ (1, g)`. -/
theorem tameExtension_splitting_apply (g : ArcGroup ℚ (LaurentPolynomial ℚ) ℚ) :
    tameExtension.splitting g = ⟨1, ArcGroup.toLoopGroup ℚ _ ℚ g⟩ := rfl

/-- Identification (of the carrier `TameExt`, not of the structure): the product is
`(a, f)(b, g) = (a b lc(f)^{ord g}, f g)`, with `lc` and `ord` read off
`f(T), g(T) ∈ ℚ((t))ˣ`. -/
theorem tameExtension_mul (x y : TameExt) :
    x * y = ⟨x.fst * y.fst *
      lc (evalT _ x.snd) ^ (ord (evalT _ y.snd)).toAdd, x.snd * y.snd⟩ := rfl

/-- The support file's `gmLoop` is `gmPoint` at `k = ℚ`. -/
theorem gmPoint_eq_gmLoop (u : (LaurentSeries ℚ)ˣ) : gmPoint (k := ℚ) u = gmLoop u := rfl

/-- The source's isomorphism `G(O) × G_m ≅ G(O)♮`, at `B = G = 𝔾_m` (so `B+ = G(O)`; the case
`iwahoriSubgroup_id` calls degenerate). It is the instance of `iwahoriProdEquiv`, which holds
for every `LoopGroup.CentralExtension` (also for `trivialExtension`); it does not separate. The
statement does not name the map; it is `(b, z) ↦ s(b) z` (`iwahoriProdHom`; computed in
`tameExtension_iwahoriProdEquiv_apply`).
See more: beilinson-drinfeld-hitchin, §7.15.1, unnumbered, p. 360. -/
theorem tameExtension_iwahoriProdEquiv :
    Nonempty (↥(iwahoriSubgroup ℚ (LaurentPolynomial ℚ) (BialgHom.id ℚ _) ℚ) × ℚˣ ≃*
      ↥(tameExtension.extendedIwahori (BialgHom.id ℚ (LaurentPolynomial ℚ)))) :=
  ⟨iwahoriProdEquiv tameExtension _⟩

/-- At `tameExtension`, `B = G`, the isomorphism `G(O) × ℚˣ ≅ G(O)♮` sends `(b, z)` to
`(z, b)`: the central coordinate is `z` and the loop is `b`. -/
theorem tameExtension_iwahoriProdEquiv_apply
    (b : ↥(iwahoriSubgroup ℚ (LaurentPolynomial ℚ) (BialgHom.id ℚ _) ℚ)) (z : ℚˣ) :
    (iwahoriProdEquiv tameExtension (BialgHom.id ℚ _) (b, z) : TameExt) =
      ⟨z, ArcGroup.toLoopGroup ℚ _ ℚ b⟩ := by
  refine TwistedProd.ext ?_ (mul_one _)
  change 1 * z * loopLc (ArcGroup.toLoopGroup ℚ _ ℚ b) ^ (loopOrd 1).toAdd = z
  rw [map_one, toAdd_one, zpow_zero, one_mul, mul_one]

/-- Non-degeneracy: the lifts of `t` and of the constant loop `2` do not commute in the carrier
`TameExt`, so `TameExt` is not commutative and `central_mem_center` is not automatic (the
commutator identity is `TameExtensionModel.lift_two_mul_lift_t`, not this statement). -/
theorem tameExtension_not_comm :
    (⟨1, gmPoint tUnit⟩ : TameExt) * ⟨1, gmPoint twoUnit⟩ ≠
      (⟨1, gmPoint twoUnit⟩ : TameExt) * ⟨1, gmPoint tUnit⟩ := by
  intro h
  rw [gmPoint_eq_gmLoop, gmPoint_eq_gmLoop, lift_two_mul_lift_t] at h
  have h1 := congrArg Units.val (congrArg TwistedProd.fst (mul_eq_right.mp h.symm))
  change (2 : ℚ) = 1 at h1
  norm_num at h1

/-- The degenerate term on record splits: `(a, g) ↦ a` retracts its central `ℚˣ`. -/
theorem trivialExtension_retraction :
    (MonoidHom.fst ℚˣ (LoopGroup ℚ (LaurentPolynomial ℚ) ℚ)).comp
      (trivialExtension (k := ℚ) (H := LaurentPolynomial ℚ)).central = MonoidHom.id _ := rfl

/-- Separation from `trivialExtension`: no homomorphism retracts the central `ℚˣ` of
`tameExtension`, so it is not the split extension. -/
theorem tameExtension_not_split :
    ¬ ∃ r : TameExt →* ℚˣ, r.comp tameExtension.central = MonoidHom.id _ :=
  not_exists_retraction

end TameExtension

end AffineFlagSanity

