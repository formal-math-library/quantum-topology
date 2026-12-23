import Canon.RepresentationTheory.Smooth.ParabolicLevi.CompositionFunctor
import Canon.RepresentationTheory.Smooth.GeometricLemma.Subfunctor
import Canon.RepresentationTheory.Smooth.GeometricLemma.Subfunctor.Sanity
import Mathlib.GroupTheory.SpecificGroups.Dihedral

open MeasureTheory Representation DihedralGroup

noncomputable section

namespace CompositionFunctorSanity

/-- The discrete topology on `D₃`. -/
instance : TopologicalSpace (DihedralGroup 3) := ⊥

instance : DiscreteTopology (DihedralGroup 3) := ⟨rfl⟩

/-- The discrete (Borel) measurable structure on `D₃`. -/
instance : MeasurableSpace (DihedralGroup 3) := ⊤

instance : DiscreteMeasurableSpace (DihedralGroup 3) := ⟨fun _ => trivial⟩

/-- The character `(1, z) ↦ z` of `U = ker fst = 1 × ℂˣ ≤ ℂˣ × ℂˣ`. -/
def θ₀ : (MonoidHom.fst ℂˣ ℂˣ).ker →* ℂˣ :=
  (MonoidHom.snd ℂˣ ℂˣ).comp (MonoidHom.fst ℂˣ ℂˣ).ker.subtype

/-- The sign character of `D₃`: rotations `↦ 1`, reflections `↦ -1`. -/
def sgn : DihedralGroup 3 →* ℤˣ where
  toFun
    | r _ => 1
    | sr _ => -1
  map_one' := rfl
  map_mul' := by decide

/-- The sign character of `D₃`, into `ℂˣ`. -/
def χ₀ : DihedralGroup 3 →* ℂˣ := (Units.map (Int.castRingHom ℂ).toMonoidHom).comp sgn

/-- `ψ = χ₀` on `V = D₃`. -/
def ψ₀ : (⊤ : Subgroup (DihedralGroup 3)) →* ℂˣ := χ₀.comp (⊤ : Subgroup _).subtype

/-- The sign line: `T(g) = sgn(g)` on `ℂ`. -/
def T₀ : Representation ℂ (DihedralGroup 3) ℂ := twist (Representation.trivial ℂ _ ℂ) χ₀

/-- `N = D₃` normalises `V = D₃`. -/
theorem hNV₀ : (⊤ : Subgroup (DihedralGroup 3)) ≤ Subgroup.normalizer
    ((⊤ : Subgroup (DihedralGroup 3)) : Set (DihedralGroup 3)) := fun _ _ => by
  rw [Subgroup.normalizer_eq_top]; exact Subgroup.mem_top _

/-- `ψ₀(nvn⁻¹) = ψ₀(v)` (`ℤˣ` is abelian). -/
theorem hψ₀ (n : (⊤ : Subgroup (DihedralGroup 3))) (v : (⊤ : Subgroup (DihedralGroup 3))) :
    ψ₀ ⟨n * v * (n : DihedralGroup 3)⁻¹,
      (Subgroup.mem_normalizer_iff.1 (hNV₀ n.2) v).1 v.2⟩ = ψ₀ v :=
  congrArg (Units.map (Int.castRingHom ℂ).toMonoidHom)
    (show sgn ((n : DihedralGroup 3) * v * (n : DihedralGroup 3)⁻¹) = sgn v by
      rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm])

section Coset

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- `δ(g)(Ph) = Phg⁻¹`. -/
theorem rightCosetAction_mk (P : Subgroup G) (g h : G) :
    P.rightCosetAction g (Quotient.mk _ h) = Quotient.mk _ (h * g⁻¹) :=
  rfl

/-- The stabiliser of the base point `P·e ∈ P\G` is `P`. -/
theorem rightCosetAction_one_eq_iff (P : Subgroup G) (g : G) :
    P.rightCosetAction g (Quotient.mk _ 1) = Quotient.mk _ 1 ↔ g ∈ P := by
  rw [rightCosetAction_mk, one_mul, Quotient.eq]
  exact QuotientGroup.rightRel_apply.trans (by rw [inv_inv, one_mul])

/-- `P = G`: `X` is a point and `δ` is trivial. -/
theorem rightCosetAction_top (g : G) (x : Quotient (QuotientGroup.rightRel (⊤ : Subgroup G))) :
    (⊤ : Subgroup G).rightCosetAction g x = x :=
  Quotient.inductionOn' x fun _ =>
    Quotient.sound (QuotientGroup.rightRel_apply.2 (Subgroup.mem_top _))

/-- In `D₃ = ⊥\D₃`, `δ(r 1)` moves the base point (`r 1 ∉ ⊥`). -/
theorem rightCosetAction_dihedral :
    (⊥ : Subgroup (DihedralGroup 3)).rightCosetAction (r 1) (Quotient.mk _ 1) ≠
      Quotient.mk _ 1 := by
  rw [Ne, rightCosetAction_one_eq_iff, Subgroup.mem_bot]
  decide

end Coset

section Modulus

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]

/-- `conjContinuousMulEquiv` is `h ↦ khk⁻¹`. -/
theorem conjContinuousMulEquiv_apply (H : Subgroup K) {k : K}
    (hk : k ∈ Subgroup.normalizer (H : Set K)) (h : H) :
    (H.conjContinuousMulEquiv hk h : K) = k * h * k⁻¹ :=
  rfl

/-- In `D₃`, conjugation by the reflection `sr 0` sends the rotation `r 1` to `r 2 = r 1⁻¹`. -/
theorem conjContinuousMulEquiv_dihedral :
    ((⊤ : Subgroup (DihedralGroup 3)).conjContinuousMulEquiv (k := sr 0)
      (by rw [Subgroup.normalizer_eq_top]; exact Subgroup.mem_top _)
      ⟨r 1, Subgroup.mem_top _⟩ : DihedralGroup 3) = r 2 := by
  rw [conjContinuousMulEquiv_apply]
  decide

variable [MeasurableSpace K] [BorelSpace K]

/-- `(mod_H^{1/2})² = mod_H`, Mathlib's `mulEquivHaarChar` of `h ↦ khk⁻¹`. -/
theorem sqrtConjModulus_sq (H : Subgroup K) [LocallyCompactSpace H] {M : Type*} [Group M]
    (φ : M →* K) (hφ : ∀ m, φ m ∈ Subgroup.normalizer (H : Set K)) (m : M) :
    ((H.sqrtConjModulus φ hφ m : ℂˣ) : ℂ) ^ 2 =
      ((mulEquivHaarChar (H.conjContinuousMulEquiv (hφ m)) : ℝ) : ℂ) := by
  simp only [Subgroup.sqrtConjModulus, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0]
  rw [← Complex.ofReal_pow, ← NNReal.coe_pow, NNReal.sq_sqrt]

/-- A compact `H` is unimodular for every conjugation: `mod_H^{1/2} = 1`. -/
theorem sqrtConjModulus_of_compactSpace (H : Subgroup K) [LocallyCompactSpace H] [CompactSpace H]
    {M : Type*} [Group M] (φ : M →* K) (hφ : ∀ m, φ m ∈ Subgroup.normalizer (H : Set K)) :
    H.sqrtConjModulus φ hφ = 1 :=
  MonoidHom.ext fun m => Units.ext (by
    simp [Subgroup.sqrtConjModulus, mulEquivHaarChar_eq_one_of_compactSpace])

/-- Agreement with `GeometricLemma.Subfunctor`: `(mod_H^{1/2})² = conjModulusCharacter`, the
modulus `μ(kEk⁻¹) = mod_H(k) μ(E)` that module checked against BZ 1.7. -/
theorem sqrtConjModulus_sq_eq_conjModulusCharacter (H : Subgroup K) [LocallyCompactSpace H]
    (μ : Measure H) [μ.IsHaarMeasure] [μ.Regular] {M : Type*} [Group M] (φ : M →* K)
    (hφ : ∀ m, φ m ∈ Subgroup.normalizer (H : Set K))
    (hφ' : ∀ m, H.map (MulAut.conj (φ m) : K →* K) = H) (m : M) :
    ((H.sqrtConjModulus φ hφ m : ℂˣ) : ℂ) ^ 2 =
      (((H.conjModulusCharacter μ φ hφ' m : NNReal) : ℝ) : ℂ) := by
  rw [sqrtConjModulus_sq, SubfunctorSanity.conjModulusCharacter_eq_mulEquivHaarChar]
  exact congrArg (fun ϕ => ((mulEquivHaarChar ϕ : ℝ) : ℂ))
    (ContinuousMulEquiv.ext fun _ => Subtype.ext rfl)

end Modulus

section Extension

variable {P M : Type*} [Group P] [Group M] (π : P →* M) (ι : M →* P) (hπ : ∀ m, π (ι m) = m)
  (θ : π.ker →* ℂˣ) (hθ : ∀ (m : M) (u : π.ker), θ (MulAut.conjNormal (ι m) u) = θ u)

/-- The extension restricts to `θ` on `U = ker π`. -/
theorem kerCharExtend_ker (u : π.ker) : π.kerCharExtend ι hπ θ hθ u = θ u :=
  congrArg θ (Subtype.ext (by simp [MonoidHom.mem_ker.1 u.2]))

/-- The extension is trivial on the Levi `ι(M)`. -/
theorem kerCharExtend_section (m : M) : π.kerCharExtend ι hπ θ hθ (ι m) = 1 :=
  (congrArg θ (Subtype.ext (by simp [hπ]))).trans θ.map_one

/-- For `P = ℂˣ × ℂˣ`, `U = 1 × ℂˣ`, `θ(1, z) = z`: the extension takes `(1, -1)` to `-1`. -/
theorem kerCharExtend_units :
    (MonoidHom.fst ℂˣ ℂˣ).kerCharExtend (MonoidHom.inl ℂˣ ℂˣ) (fun _ => rfl) θ₀
      (fun _ _ => congrArg θ₀ (Subtype.ext (by
        simp only [MulAut.conjNormal_apply]; exact mul_inv_cancel_comm _ _))) (1, -1) = -1 := by
  simp [MonoidHom.kerCharExtend, θ₀]

end Extension

section Functor

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] {L L' L'' W : Type*} [AddCommGroup L] [Module ℂ L] [AddCommGroup L']
  [Module ℂ L'] [AddCommGroup L''] [Module ℂ L''] [AddCommGroup W] [Module ℂ W]
  {P M N V : Subgroup G} (hMP : M ≤ P) (π : P →* M)
  (hπ : ∀ m, π (Subgroup.inclusion hMP m) = m) [LocallyCompactSpace π.ker] (θ : π.ker →* ℂˣ)
  (hθ : ∀ (m : M) (u : π.ker), θ (MulAut.conjNormal (Subgroup.inclusion hMP m) u) = θ u)
  (hNV : N ≤ Subgroup.normalizer (V : Set G)) [LocallyCompactSpace V] (ψ : V →* ℂˣ)
  (hψ : ∀ (n : N) (v : V),
    ψ ⟨n * v * (n : G)⁻¹, (Subgroup.mem_normalizer_iff.1 (hNV n.2) v).1 v.2⟩ = ψ v)

/-- The functions of `i_{U,θ}(ρ)` satisfy `f(ug) = θ(u) f(g)` for `u ∈ U`. -/
theorem normalizedCompactInduction_ker (ρ : Representation ℂ M L) (g : G) (f : _) (u : π.ker)
    (x : G) :
    (normalizedCompactInduction hMP π hπ θ hθ ρ g f : G → L) (((u : P) : G) * x) =
      ((θ u : ℂˣ) : ℂ) • (normalizedCompactInduction hMP π hπ θ hθ ρ g f : G → L) x := by
  rw [(normalizedCompactInduction hMP π hπ θ hθ ρ g f).2.1 u x]
  simp [kerCharExtend_ker, MonoidHom.mem_ker.1 u.2]

/-- The functions of `i_{U,θ}(ρ)` satisfy `f(mg) = mod_U^{1/2}(m) ρ(m) f(g)` for `m ∈ M`. -/
theorem normalizedCompactInduction_levi (ρ : Representation ℂ M L) (g : G) (f : _) (m : M)
    (x : G) :
    (normalizedCompactInduction hMP π hπ θ hθ ρ g f : G → L)
        (((Subgroup.inclusion hMP m : P) : G) * x) =
      ((π.ker.sqrtConjModulus (Subgroup.inclusion hMP) (fun _ => by
          rw [Subgroup.normalizer_eq_top]; exact Subgroup.mem_top _) m : ℂˣ) : ℂ) •
        ρ m ((normalizedCompactInduction hMP π hπ θ hθ ρ g f : G → L) x) := by
  rw [(normalizedCompactInduction hMP π hπ θ hθ ρ g f).2.1 _ x]
  simp [kerCharExtend_section, hπ]

/-- `n ∈ N` acts on `r_{V,ψ}(T)` by `mod_V^{-1/2}(n) T(n)`. -/
theorem normalizedTwistedJacquet_mk (T : Representation ℂ G W) (n : N) (f : W) :
    normalizedTwistedJacquet hNV ψ hψ T n (Coinvariants.mk _ f) =
      (((V.sqrtConjModulus N.subtype fun n => hNV n.2)⁻¹ n : ℂˣ) : ℂ) •
        Coinvariants.mk _ (T n f) :=
  rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [LocallyCompactSpace V] in
/-- In `r_{V,ψ}(T) = E/E(V,ψ)`: `T(v)ξ ≡ ψ(v)ξ`. -/
theorem normalizedTwistedJacquet_relation (T : Representation ℂ G W) (v : V) (f : W) :
    Coinvariants.mk (twist (T.comp V.subtype) ψ⁻¹) (T v f) =
      ((ψ v : ℂˣ) : ℂ) • Coinvariants.mk (twist (T.comp V.subtype) ψ⁻¹) f := by
  have h := Coinvariants.mk_self_apply (twist (T.comp V.subtype) ψ⁻¹) v f
  rw [← h, twist_apply, LinearMap.smul_apply, map_smul, smul_smul, MonoidHom.inv_apply,
    ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
  rfl

/-- `F(ρ)(n)` is `mod_V^{-1/2}(n)` times the class of the right translate by `n`. -/
theorem compositionFunctor_mk (ρ : Representation ℂ M L) (n : N) (f : _) :
    compositionFunctor hMP π hπ θ hθ hNV ψ hψ ρ n (Coinvariants.mk _ f) =
      (((V.sqrtConjModulus N.subtype fun n => hNV n.2)⁻¹ n : ℂˣ) : ℂ) •
        Coinvariants.mk _ (normalizedCompactInduction hMP π hπ θ hθ ρ n f) :=
  rfl

/-- `V ∩ N` acts on `F(ρ)` through `mod_V^{-1/2}·ψ`: `F(ρ)(n)[f] = mod_V^{-1/2}(n) ψ(n) [f]`
for `n ∈ N ∩ V`. -/
theorem compositionFunctor_mk_of_mem (ρ : Representation ℂ M L) (n : N) (hn : (n : G) ∈ V)
    (f : _) :
    compositionFunctor hMP π hπ θ hθ hNV ψ hψ ρ n (Coinvariants.mk _ f) =
      (((V.sqrtConjModulus N.subtype fun n => hNV n.2)⁻¹ n : ℂˣ) : ℂ) •
        ((ψ ⟨n, hn⟩ : ℂˣ) : ℂ) • Coinvariants.mk _ f := by
  rw [compositionFunctor_mk]
  exact congrArg _ (normalizedTwistedJacquet_relation ψ
    (normalizedCompactInduction hMP π hπ θ hθ ρ) ⟨n, hn⟩ f)

/-- `F(id_ρ) = id_{F(ρ)}`. -/
theorem compositionFunctorMap_id (ρ : Representation ℂ M L) :
    compositionFunctorMap hMP π hπ θ hθ hNV ψ hψ (IntertwiningMap.id ρ) =
      IntertwiningMap.id _ :=
  IntertwiningMap.ext (Coinvariants.hom_ext (LinearMap.ext fun _ => rfl))

/-- `F(T' ∘ T) = F(T') ∘ F(T)`. -/
theorem compositionFunctorMap_comp {ρ : Representation ℂ M L} {ρ' : Representation ℂ M L'}
    {ρ'' : Representation ℂ M L''} (T : ρ.IntertwiningMap ρ') (T' : ρ'.IntertwiningMap ρ'') :
    compositionFunctorMap hMP π hπ θ hθ hNV ψ hψ (T'.comp T) =
      (compositionFunctorMap hMP π hπ θ hθ hNV ψ hψ T').comp
        (compositionFunctorMap hMP π hπ θ hθ hNV ψ hψ T) :=
  IntertwiningMap.ext (Coinvariants.hom_ext (LinearMap.ext fun _ => rfl))

/-- Agreement with `GeometricLemma.Subfunctor`: `r_{V,ψ}(c-Ind_P^G σ)` is `jacquetInducedRep` at the
normalising character `χ = mod_V^{-1/2}`. -/
theorem normalizedTwistedJacquet_compactInducedRep (σ : Representation ℂ P L) :
    normalizedTwistedJacquet hNV ψ hψ (P.compactInducedRep σ) =
      P.jacquetInducedRep σ V N ψ (fun n v => (Subgroup.mem_normalizer_iff.1 (hNV n.2) v).1 v.2)
        hψ (V.sqrtConjModulus N.subtype fun n => hNV n.2)⁻¹ :=
  rfl

end Functor

/-- `D₃` is compact, so `mod_{D₃}^{1/2} = 1` (the only value proved; it is also a fallback's). -/
theorem sqrtConjModulus_dihedral :
    (⊤ : Subgroup (DihedralGroup 3)).sqrtConjModulus (MonoidHom.id _)
      (fun _ => by rw [Subgroup.normalizer_eq_top]; exact Subgroup.mem_top _) = 1 :=
  sqrtConjModulus_of_compactSpace _ _ _

/-- `r_{V,ψ}` of the sign line at `V = N = D₃`, `ψ = sgn`: the class `[1]` is nonzero (`ψ⁻¹T` is
trivial, so nothing is killed) and the reflection `sr 0` acts on it by `-1`. With `ψ` dropped
from the relation, `T(sr 0)1 - 1 = -2` would kill `[1]`. -/
theorem normalizedTwistedJacquet_sign :
    normalizedTwistedJacquet hNV₀ ψ₀ hψ₀ T₀ ⟨sr 0, Subgroup.mem_top _⟩
        (Coinvariants.mk _ 1) = -Coinvariants.mk _ 1 ∧
      Coinvariants.mk (twist (T₀.comp (⊤ : Subgroup (DihedralGroup 3)).subtype) ψ₀⁻¹)
        (1 : ℂ) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · rw [normalizedTwistedJacquet_mk, sqrtConjModulus_of_compactSpace]
    have h : T₀ (sr 0) (1 : ℂ) = -1 := by
      simp only [T₀, χ₀, RingHom.toMonoidHom_eq_coe, twist_apply, MonoidHom.coe_comp,
        Function.comp_apply, Units.coe_map, MonoidHom.coe_coe, eq_intCast, isTrivial_def,
        LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul, mul_one,
        show sgn (sr 0) = -1 from rfl, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    simp only [MonoidHom.inv_apply, MonoidHom.one_apply, inv_one, Units.val_one, h, map_neg,
      smul_neg, one_smul]
  · have hk : Coinvariants.ker
        (twist (T₀.comp (⊤ : Subgroup (DihedralGroup 3)).subtype) ψ₀⁻¹) = ⊥ := by
      refine eq_bot_iff.2 (Submodule.span_le.2 ?_)
      rintro _ ⟨⟨g, x⟩, rfl⟩
      simp only [Submodule.bot_coe, T₀, ψ₀, twist_apply, MonoidHom.inv_apply, MonoidHom.coe_comp,
        Subgroup.coe_subtype, Function.comp_apply, Units.val_inv_eq_inv_val, isTrivial_def, ne_eq,
        Units.ne_zero, not_false_eq_true, inv_smul_smul₀, LinearMap.id_coe, id_eq, sub_self,
        Set.mem_singleton_iff]
    rw [Ne, Coinvariants.mk_eq_zero, hk, Submodule.mem_bot]
    exact one_ne_zero

end CompositionFunctorSanity
