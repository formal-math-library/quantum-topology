import Canon.RepresentationTheory.Smooth.GeometricLemma
import Mathlib.RepresentationTheory.Coinvariants
import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar

open Representation
open scoped Pointwise

noncomputable section

namespace Subgroup

variable {G : Type*} [Group G]

/-- `H` is decomposable with respect to the pair `(M, U)`: `H ∩ MU = (H ∩ M)(H ∩ U)`.
See more: bernstein-zelevinsky-induced, §5.1, unnumbered.
Catalogue: nt-def-decomposable-subgroup-with-respect-to-a-levi-pair. -/
def IsDecomposable (H M U : Subgroup G) : Prop :=
  (H : Set G) ∩ ((M : Set G) * U) = ((H ⊓ M : Subgroup G) : Set G) * ((H ⊓ U : Subgroup G) : Set G)

variable [TopologicalSpace G] {L : Type*} [AddCommGroup L] [Module ℂ L]

/-- The action `v ↦ ψ''(v)⁻¹ ρ(v)` of `V'' = M ∩ w⁻¹Vw` on `L`, `ψ''(v) = ψ(wvw⁻¹)`; its
coinvariants are the `ψ''`-localisation `r_{V'',ψ''}(L) = L / L(V'',ψ'')`.
See more: bernstein-zelevinsky-induced, §5.1, unnumbered.
Catalogue: nt-con-the-functor-phi-z-associated-to-a-q-orbit-z. -/
def orbitLocalisationRep (M V : Subgroup G) (ψ : V →* ℂˣ) (w : G) (ρ : Representation ℂ M L) :
    Representation ℂ ↥(M ⊓ V.comap (MulAut.conj w : G →* G)) L :=
  Representation.twist
    (ρ.comp (inclusion (inf_le_left : M ⊓ V.comap (MulAut.conj w : G →* G) ≤ M)))
    (ψ.comp (((MulAut.conj w : G →* G).comp
      (M ⊓ V.comap (MulAut.conj w : G →* G)).subtype).codRestrict V fun v => (mem_inf.1 v.2).2))⁻¹

open Classical in
/-- `Φ_Z(ρ)`, for `w` with `Pw⁻¹ ∈ Z`: if `θ(u) = ψ(wuw⁻¹)` on `U ∩ w⁻¹Vw` (condition `(θ)`), the
`f : N → r_{V'',ψ''}(L)` with `f(u''n''n) = θ''(u'') ε(m) ρ''(m) f(n)` for `u'' ∈ N ∩ wUw⁻¹`,
`n'' = wmw⁻¹`, `m ∈ M'' = M ∩ w⁻¹Nw`, invariant under an open subgroup on the right and
compactly supported modulo `U''N''` (i.e. `i_{U'',θ''} ∘ w ∘ ε ∘ r_{V'',ψ''}`); otherwise `0`.
See more: bernstein-zelevinsky-induced, §5.1, unnumbered.
Catalogue: nt-con-the-functor-phi-z-associated-to-a-q-orbit-z. -/
def orbitFunctorSpace (M U N V : Subgroup G) (θ : U →* ℂˣ) (ψ : V →* ℂˣ) (w : G)
    (ε : ↥(M ⊓ N.comap (MulAut.conj w : G →* G)) →* ℂˣ) (ρ : Representation ℂ M L) :
    Submodule ℂ (N → Coinvariants (M.orbitLocalisationRep V ψ w ρ)) :=
  if ∀ u : ↥(U ⊓ V.comap (MulAut.conj w : G →* G)),
      θ ⟨u, (mem_inf.1 u.2).1⟩ = ψ ⟨MulAut.conj w (u : G), (mem_inf.1 u.2).2⟩ then
    { carrier := {f | (∀ (u : ↥(U ⊓ N.comap (MulAut.conj w : G →* G)))
          (m : ↥(M ⊓ N.comap (MulAut.conj w : G →* G))) (n : N), ∃ ℓ : L,
            f n = Coinvariants.mk (M.orbitLocalisationRep V ψ w ρ) ℓ ∧
            f (⟨MulAut.conj w (u : G), (mem_inf.1 u.2).2⟩ *
                ⟨MulAut.conj w (m : G), (mem_inf.1 m.2).2⟩ * n) =
              ((θ ⟨u, (mem_inf.1 u.2).1⟩ * ε m : ℂˣ) : ℂ) •
                Coinvariants.mk (M.orbitLocalisationRep V ψ w ρ) (ρ ⟨m, (mem_inf.1 m.2).1⟩ ℓ)) ∧
        (∃ K : Subgroup N, IsOpen (K : Set N) ∧ ∀ n, ∀ k ∈ K, f (n * k) = f n) ∧
        ∃ C : Set N, IsCompact C ∧ Function.support f ⊆ {x : N | MulAut.conj w⁻¹ (x : G) ∈
          (U : Set G) * ((M ⊓ N.comap (MulAut.conj w : G →* G) : Subgroup G) : Set G)} * C}
      zero_mem' := ⟨fun _ _ _ => ⟨0, by simp only [Pi.zero_apply, map_zero],
        by simp only [Pi.zero_apply, map_zero, smul_zero]⟩, ⟨⊤, isOpen_univ, fun _ _ _ => rfl⟩,
        ∅, isCompact_empty, by simp only [Function.support_zero, Set.empty_subset]⟩
      add_mem' := by
        rintro f f' ⟨hf, ⟨K, hK, hfK⟩, C, hC, hfC⟩ ⟨hf', ⟨K', hK', hfK'⟩, C', hC', hfC'⟩
        refine ⟨fun u m n => ?_, ⟨K ⊓ K', hK.inter hK', fun n k hk => ?_⟩, C ∪ C',
          hC.union hC', ?_⟩
        · obtain ⟨ℓ, h₁, h₂⟩ := hf u m n
          obtain ⟨ℓ', h₁', h₂'⟩ := hf' u m n
          exact ⟨ℓ + ℓ', by simp only [Pi.add_apply, h₁, h₁', map_add],
            by simp only [Pi.add_apply, h₂, h₂', map_add, smul_add]⟩
        · simp only [Pi.add_apply, hfK n k hk.1, hfK' n k hk.2]
        · rw [Set.mul_union]
          exact (Function.support_add _ _).trans (Set.union_subset_union hfC hfC')
      smul_mem' := by
        rintro c f ⟨hf, ⟨K, hK, hfK⟩, C, hC, hfC⟩
        refine ⟨fun u m n => ?_, ⟨K, hK, fun n k hk => by simp only [Pi.smul_apply, hfK n k hk]⟩,
          C, hC, (Function.support_const_smul_subset c f).trans hfC⟩
        obtain ⟨ℓ, h₁, h₂⟩ := hf u m n
        exact ⟨c • ℓ, by rw [Pi.smul_apply, h₁, map_smul],
          by rw [Pi.smul_apply, h₂, map_smul, map_smul, smul_comm]⟩ }
  else ⊥

variable [IsTopologicalGroup G]

/-- The action `(n₀ · f)(n) = f(n n₀)` of `N` on `Φ_Z(ρ)` by right translation.
See more: bernstein-zelevinsky-induced, §5.1, unnumbered.
Catalogue: nt-con-the-functor-phi-z-associated-to-a-q-orbit-z. -/
def orbitFunctorRep (M U N V : Subgroup G) (θ : U →* ℂˣ) (ψ : V →* ℂˣ) (w : G)
    (ε : ↥(M ⊓ N.comap (MulAut.conj w : G →* G)) →* ℂˣ) (ρ : Representation ℂ M L) :
    Representation ℂ N (M.orbitFunctorSpace U N V θ ψ w ε ρ) where
  toFun n₀ := (LinearMap.funLeft ℂ _ (· * n₀)).restrict fun f hf => by
    unfold orbitFunctorSpace at hf ⊢
    split_ifs at hf ⊢ with hθ
    · obtain ⟨hf, ⟨K, hK, hfK⟩, C, hC, hfC⟩ := hf
      let K' := K.comap (MulAut.conj n₀⁻¹).toMonoidHom
      have hK' : (K' : Set N) = (fun x => n₀⁻¹ * x * n₀) ⁻¹' K := by
        ext
        simp only [map_inv, MulEquiv.toMonoidHom_eq_coe, coe_comap, MonoidHom.coe_coe,
          MulAut.coe_inv, Set.mem_preimage, MulAut.conj_symm_apply, SetLike.mem_coe, K']
      refine ⟨fun u m n => ?_, ⟨K', hK' ▸ hK.preimage (by fun_prop), fun x k hk => ?_⟩,
        C * {n₀⁻¹}, hC.mul isCompact_singleton, fun x hx => ?_⟩
      · obtain ⟨ℓ, h₁, h₂⟩ := hf u m (n * n₀)
        exact ⟨ℓ, h₁, by simpa only [LinearMap.funLeft_apply, mul_assoc] using h₂⟩
      · have hk' : n₀⁻¹ * k * n₀ ∈ K := by
          simpa only [map_inv, MulEquiv.toMonoidHom_eq_coe, mem_comap, MonoidHom.coe_coe,
            MulAut.inv_apply, MulAut.conj_symm_apply, K'] using hk
        simp only [LinearMap.funLeft_apply]
        rw [← hfK (x * n₀) _ hk']; congr 1; group
      · obtain ⟨s, hs, c, hc, e⟩ := hfC (show x * n₀ ∈ Function.support f from hx)
        exact ⟨s, hs, c * n₀⁻¹, ⟨c, hc, n₀⁻¹, rfl, rfl⟩, (mul_assoc s c n₀⁻¹).symm.trans
          (by rw [show s * c = x * n₀ from e, mul_inv_cancel_right])⟩
    · rw [Submodule.mem_bot] at hf ⊢
      rw [hf, map_zero]
  map_one' := by
    ext
    simp only [mul_one, LinearMap.coe_restrict_apply, LinearMap.funLeft_apply, Module.End.one_apply]
  map_mul' a b := by ext f x; exact congrArg f.1 (mul_assoc x a b).symm

/-- The action `v ↦ ψ(v)⁻¹ T(v)` of `V` on `i(L)`, `T = c-Ind_P^G σ`; its coinvariants are the
`ψ`-localisation `F(σ) = r_{V,ψ}(T) = i(L) / i(L)(V,ψ)`.
See more: bernstein-zelevinsky-induced, §5.3, unnumbered.
Catalogue: nt-con-subfunctor-f-y-for-a-q-invariant-open-subset-y. -/
def inducedLocalisationRep (P : Subgroup G) (σ : Representation ℂ P L) (V : Subgroup G)
    (ψ : V →* ℂˣ) : Representation ℂ V (P.inducedSpace σ) :=
  Representation.twist ((P.compactInducedRep σ).comp V.subtype) ψ⁻¹

/-- The action `n ↦ χ(n) T(n)` of `N` on `F(σ) = r_{V,ψ}(T)`, induced by `T|_N` for `N` normalising
`V` with `ψ(nvn⁻¹) = ψ(v)` (BZ 5.1 (1): `T(n)` preserves `E(V,ψ)`); `χ` is the normalising
character, BZ's `mod_V^{-1/2}` (an argument; `χ = 1` is the unnormalised action).
See more: bernstein-zelevinsky-induced, §5.3, unnumbered.
Catalogue: nt-con-subfunctor-f-y-for-a-q-invariant-open-subset-y. -/
def jacquetInducedRep (P : Subgroup G) (σ : Representation ℂ P L) (V N : Subgroup G)
    (ψ : V →* ℂˣ) (hN : ∀ (n : N) (v : V), (n : G) * v * (n : G)⁻¹ ∈ V)
    (hψ : ∀ (n : N) (v : V), ψ ⟨_, hN n v⟩ = ψ v) (χ : N →* ℂˣ) :
    Representation ℂ N (Coinvariants (P.inducedLocalisationRep σ V ψ)) :=
  Representation.twist
    { toFun := fun n => Submodule.mapQ _ _ (P.compactInducedRep σ n) <| Submodule.span_le.2 <| by
        rintro _ ⟨⟨v, f⟩, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap]
        have key : P.compactInducedRep σ ((n : G) * v * (n : G)⁻¹) (P.compactInducedRep σ n f) =
            P.compactInducedRep σ n (P.compactInducedRep σ v f) := by
          rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul,
            Module.End.mul_apply]
        refine Coinvariants.mem_ker_of_eq ⟨_, hN n v⟩ (P.compactInducedRep σ n f) _ ?_
        simp only [inducedLocalisationRep, Representation.twist, MonoidHom.comp_apply,
          MonoidHom.coe_mk, OneHom.coe_mk, coe_subtype, map_sub, LinearMap.smul_apply,
          map_smul, MonoidHom.inv_apply, hψ, key]
      map_one' := by
        ext f
        change Submodule.Quotient.mk (P.compactInducedRep σ ((1 : N) : G) f) =
          Submodule.Quotient.mk f
        rw [coe_one, map_one, Module.End.one_apply]
      map_mul' := fun a b => by
        ext f
        change Submodule.Quotient.mk (P.compactInducedRep σ ((a * b : N) : G) f) =
          Submodule.Quotient.mk (P.compactInducedRep σ a (P.compactInducedRep σ b f))
        rw [coe_mul, map_mul, Module.End.mul_apply] } χ

/-- `F_Y(σ) ⊆ F(σ) = r_{V,ψ}(T)`: the image of the subspace `i_Y(L) ⊆ i(L)` of the functions
vanishing outside `PY = {g | Pg ∈ Y}`.
See more: bernstein-zelevinsky-induced, §5.3, unnumbered.
Catalogue: nt-con-subfunctor-f-y-for-a-q-invariant-open-subset-y. -/
def jacquetInducedSubspace (P : Subgroup G) (σ : Representation ℂ P L) (V : Subgroup G)
    (ψ : V →* ℂˣ) (Y : Set (Quotient (QuotientGroup.rightRel P))) :
    Submodule ℂ (Coinvariants (P.inducedLocalisationRep σ V ψ)) :=
  Submodule.map (Coinvariants.mk _) (Submodule.comap (P.inducedSpace σ).subtype
    (⨅ g ∈ {g : G | Quotient.mk _ g ∉ Y}, LinearMap.ker (LinearMap.proj g : (G → L) →ₗ[ℂ] L)))

/-- `F_Z(σ) = F_{Y ∪ Z}(σ) / F_Y(σ)` with `Y = X ∖ closure Z`.
See more: bernstein-zelevinsky-induced, §5.4, unnumbered.
Catalogue: nt-con-the-functor-f-z-for-a-locally-closed-q-invariant-subset-z. -/
abbrev jacquetInducedSubquotient (P : Subgroup G) (σ : Representation ℂ P L) (V : Subgroup G)
    (ψ : V →* ℂˣ) (Z : Set (Quotient (QuotientGroup.rightRel P))) :=
  ↥(P.jacquetInducedSubspace σ V ψ ((_root_.closure Z)ᶜ ∪ Z)) ⧸
    (P.jacquetInducedSubspace σ V ψ (_root_.closure Z)ᶜ).comap
      (P.jacquetInducedSubspace σ V ψ ((_root_.closure Z)ᶜ ∪ Z)).subtype

/-- The action of `N` on `F_Z(σ)` induced from `F(σ)`, for `Z` stable under right translation by
`N` (then so are `closure Z`, `Y = (closure Z)ᶜ` and `Y ∪ Z`, and `F_Y`, `F_{Y ∪ Z}` are stable).
See more: bernstein-zelevinsky-induced, §5.4, unnumbered.
Catalogue: nt-con-the-functor-f-z-for-a-locally-closed-q-invariant-subset-z. -/
def jacquetInducedSubquotientRep (P : Subgroup G) (σ : Representation ℂ P L) (V N : Subgroup G)
    (ψ : V →* ℂˣ) (hN : ∀ (n : N) (v : V), (n : G) * v * (n : G)⁻¹ ∈ V)
    (hψ : ∀ (n : N) (v : V), ψ ⟨_, hN n v⟩ = ψ v) (χ : N →* ℂˣ)
    (Z : Set (Quotient (QuotientGroup.rightRel P)))
    (hZ : ∀ (g : G) (n : N), Quotient.mk _ g ∈ Z → Quotient.mk _ (g * n) ∈ Z) :
    Representation ℂ N (P.jacquetInducedSubquotient σ V ψ Z) :=
  have hstab (Y : Set (Quotient (QuotientGroup.rightRel P)))
      (hY : ∀ (g : G) (n : N), Quotient.mk _ g ∈ Y → Quotient.mk _ (g * n) ∈ Y) (n : N) :
      P.jacquetInducedSubspace σ V ψ Y ≤
        (P.jacquetInducedSubspace σ V ψ Y).comap (P.jacquetInducedRep σ V N ψ hN hψ χ n) := by
    rintro _ ⟨f, hf, rfl⟩
    refine Submodule.mem_comap.2 (Submodule.smul_mem _ _
      (Submodule.mem_map.2 ⟨P.compactInducedRep σ n f, ?_, rfl⟩))
    have hY' (g : G) : Quotient.mk _ (g * n) ∈ Y ↔ Quotient.mk _ g ∈ Y :=
      ⟨fun h => by simpa only [coe_inv, mul_inv_cancel_right] using hY _ n⁻¹ h, hY g n⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.mem_iInf, Set.mem_ofPred_eq,
      LinearMap.mem_ker, LinearMap.proj_apply, Submodule.subtype_apply] at hf ⊢
    exact fun g hg => hf (g * n) (by rwa [hY'])
  have hcl (g : G) (n : N) (h : Quotient.mk _ g ∈ _root_.closure Z) :
      Quotient.mk _ (g * n) ∈ _root_.closure Z := by
    have H : ∀ ⦃a b : G⦄, (QuotientGroup.rightRel P).r a b →
        (QuotientGroup.rightRel P).r (a * n) (b * n) := fun a b hab => by
      have hab' : b * a⁻¹ ∈ P := QuotientGroup.rightRel_apply.1 hab
      refine QuotientGroup.rightRel_apply.2 ?_
      rwa [mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]
    refine map_mem_closure (f := Quotient.map' (· * (n : G)) H)
      ((continuous_mul_const (n : G)).quotient_map' H) h fun y hy => ?_
    induction y using Quotient.inductionOn with | h a => exact hZ a n hy
  have hY (g : G) (n : N) (h : Quotient.mk _ g ∈ (_root_.closure Z)ᶜ) :
      Quotient.mk _ (g * n) ∈ (_root_.closure Z)ᶜ := fun h' =>
    h (by simpa only [coe_inv, mul_inv_cancel_right] using hcl _ n⁻¹ h')
  have hs (S : Set (Quotient (QuotientGroup.rightRel P)))
      (hS : S = (_root_.closure Z)ᶜ ∨ S = (_root_.closure Z)ᶜ ∪ Z) :
      ∀ (g : G) (n : N), Quotient.mk _ g ∈ S → Quotient.mk _ (g * n) ∈ S := by
    rcases hS with rfl | rfl <;> intro g n h
    exacts [hY g n h, h.imp (hY g n) (hZ g n)]
  ((P.jacquetInducedRep σ V N ψ hN hψ χ).subrepresentation _
    (hstab _ (hs _ (by tauto)))).quotient _
    fun n _ hx => hstab _ (hs _ (by tauto)) n hx

section Modulus

open MeasureTheory MeasureTheory.Measure
open scoped NNReal

variable [MeasurableSpace G] [BorelSpace G]

/-- `mod_H ∘ φ : K → ℝ≥0ˣ`, `k ↦ conjModulus H H (φ k) μ μ` (`μ(xEx⁻¹) = mod_H(x) μ(E)`), for
`φ k` normalising `H`; a character (`mulEquivHaarChar_trans`).
See more: bernstein-zelevinsky-induced, §5.1, unnumbered.
Catalogue: nt-con-the-functor-phi-z-associated-to-a-q-orbit-z. -/
def conjModulusCharacter (H : Subgroup G) [LocallyCompactSpace H] (μ : Measure H)
    [IsHaarMeasure μ] [μ.Regular] {K : Type*} [Group K] (φ : K →* G)
    (hφ : ∀ k, H.map (MulAut.conj (φ k) : G →* G) = H) : K →* ℝ≥0ˣ :=
  have hb (ϕ : H ≃ₜ* H) : haarScalarFactor (μ.map ϕ.symm) μ = mulEquivHaarChar ϕ := by
    have hc := mulEquivHaarChar_smul_map μ ϕ.symm
    have h0 := (mulEquivHaarChar_pos ϕ.symm).ne'
    have hm : μ.map ϕ.symm = (mulEquivHaarChar ϕ.symm)⁻¹ • μ := by
      conv_rhs => rw [← hc]
      rw [smul_smul, inv_mul_cancel₀ h0, one_smul]
    have key (ν : Measure H) [IsFiniteMeasureOnCompacts ν] [IsMulLeftInvariant ν]
        (hν : ν = (mulEquivHaarChar ϕ.symm)⁻¹ • μ) :
        haarScalarFactor ν μ = (mulEquivHaarChar ϕ.symm)⁻¹ := by
      subst hν
      rw [haarScalarFactor_smul, haarScalarFactor_self, smul_eq_mul, mul_one]
    rw [key _ hm, mulEquivHaarChar_symm, inv_inv]
  have he (x : G) (hx : H.map (MulAut.conj x : G →* G) = H) : ∃ ϕ : H ≃ₜ* H,
      (∀ h, (ϕ h : G) = x * h * x⁻¹) ∧ conjModulus H H x hx μ μ = mulEquivHaarChar ϕ :=
    ⟨_, fun _ => rfl, hb _⟩
  { toFun := fun k => Units.mk0 (conjModulus H H (φ k) (hφ k) μ μ) <| by
      obtain ⟨ϕ, -, e⟩ := he _ (hφ k); rw [e]; exact (mulEquivHaarChar_pos ϕ).ne'
    map_one' := Units.ext <| by
      obtain ⟨ϕ, hϕ, e⟩ := he _ (hφ 1)
      have : ϕ = ContinuousMulEquiv.refl H := by
        ext h; simp only [hϕ, map_one, one_mul, inv_one, mul_one, ContinuousMulEquiv.coe_refl, id]
      rw [Units.val_mk0, e, this, mulEquivHaarChar_refl, Units.val_one]
    map_mul' := fun a b => Units.ext <| by
      obtain ⟨ϕ, hϕ, e⟩ := he _ (hφ (a * b))
      obtain ⟨ϕa, hϕa, ea⟩ := he _ (hφ a)
      obtain ⟨ϕb, hϕb, eb⟩ := he _ (hφ b)
      have : ϕ = ϕb.trans ϕa := by
        ext h
        simp only [hϕ, ContinuousMulEquiv.coe_trans, Function.comp_apply, hϕa, hϕb, map_mul,
          mul_inv_rev]
        group
      rw [Units.val_mul, Units.val_mk0, Units.val_mk0, Units.val_mk0, e, ea, eb, this,
        mulEquivHaarChar_trans, mul_comm] }

/-- The source's `ε = δ₁ · w⁻¹(δ₂)` with the normalisations of `r_{V'',ψ''}` (`mod_{V''}^{-1/2}`)
and `i_{U'',θ''}` (`w⁻¹(mod_{U''}^{1/2})`) folded in: for `m ∈ M'' = M ∩ w⁻¹Nw`, `n'' = wmw⁻¹`,
`(mod_U mod_{U∩w⁻¹Q}⁻¹ mod_{V''}⁻¹)(m)^{1/2} (mod_V mod_{V∩wP}⁻¹ mod_{U''})(n'')^{1/2}`, where
`δ₁ = mod_U^{1/2} mod_{U∩w⁻¹(Q)}^{-1/2}`, `δ₂ = mod_V^{1/2} mod_{V∩w(P)}^{-1/2}`, `V'' = M ∩ w⁻¹Vw`,
`U'' = N ∩ wUw⁻¹`. `Φ_Z` is `orbitFunctorSpace` at this `ε`.
See more: bernstein-zelevinsky-induced, §5.1, unnumbered.
Catalogue: nt-con-the-functor-phi-z-associated-to-a-q-orbit-z. -/
def orbitModulusTwist (P Q M U N V : Subgroup G) (w : G)
    [LocallyCompactSpace U] [LocallyCompactSpace ↥(U ⊓ Q.comap (MulAut.conj w : G →* G))]
    [LocallyCompactSpace V] [LocallyCompactSpace ↥(V ⊓ P.comap (MulAut.conj w⁻¹ : G →* G))]
    [LocallyCompactSpace ↥(M ⊓ V.comap (MulAut.conj w : G →* G))]
    [LocallyCompactSpace ↥(N ⊓ U.comap (MulAut.conj w⁻¹ : G →* G))]
    (μU : Measure U) (μUQ : Measure ↥(U ⊓ Q.comap (MulAut.conj w : G →* G)))
    (μV : Measure V) (μVP : Measure ↥(V ⊓ P.comap (MulAut.conj w⁻¹ : G →* G)))
    (μV' : Measure ↥(M ⊓ V.comap (MulAut.conj w : G →* G)))
    (μU' : Measure ↥(N ⊓ U.comap (MulAut.conj w⁻¹ : G →* G)))
    [IsHaarMeasure μU] [μU.Regular] [IsHaarMeasure μUQ] [μUQ.Regular]
    [IsHaarMeasure μV] [μV.Regular] [IsHaarMeasure μVP] [μVP.Regular]
    [IsHaarMeasure μV'] [μV'.Regular] [IsHaarMeasure μU'] [μU'.Regular]
    (hU : ∀ m : ↥(M ⊓ N.comap (MulAut.conj w : G →* G)),
      U.map (MulAut.conj (m : G) : G →* G) = U)
    (hUQ : ∀ m : ↥(M ⊓ N.comap (MulAut.conj w : G →* G)),
      (U ⊓ Q.comap (MulAut.conj w : G →* G)).map (MulAut.conj (m : G) : G →* G) =
        U ⊓ Q.comap (MulAut.conj w : G →* G))
    (hV : ∀ m : ↥(M ⊓ N.comap (MulAut.conj w : G →* G)),
      V.map (MulAut.conj (MulAut.conj w (m : G)) : G →* G) = V)
    (hVP : ∀ m : ↥(M ⊓ N.comap (MulAut.conj w : G →* G)),
      (V ⊓ P.comap (MulAut.conj w⁻¹ : G →* G)).map
        (MulAut.conj (MulAut.conj w (m : G)) : G →* G) = V ⊓ P.comap (MulAut.conj w⁻¹ : G →* G))
    (hV' : ∀ m : ↥(M ⊓ N.comap (MulAut.conj w : G →* G)),
      (M ⊓ V.comap (MulAut.conj w : G →* G)).map (MulAut.conj (m : G) : G →* G) =
        M ⊓ V.comap (MulAut.conj w : G →* G))
    (hU' : ∀ m : ↥(M ⊓ N.comap (MulAut.conj w : G →* G)),
      (N ⊓ U.comap (MulAut.conj w⁻¹ : G →* G)).map
        (MulAut.conj (MulAut.conj w (m : G)) : G →* G) = N ⊓ U.comap (MulAut.conj w⁻¹ : G →* G)) :
    ↥(M ⊓ N.comap (MulAut.conj w : G →* G)) →* ℂˣ where
  toFun m := Units.mk0 ((NNReal.sqrt
      ((U.conjModulusCharacter μU (M ⊓ N.comap (MulAut.conj w : G →* G)).subtype hU *
        (conjModulusCharacter _ μUQ (M ⊓ N.comap (MulAut.conj w : G →* G)).subtype hUQ)⁻¹ *
        V.conjModulusCharacter μV ((MulAut.conj w : G →* G).comp
          (M ⊓ N.comap (MulAut.conj w : G →* G)).subtype) hV *
        (conjModulusCharacter _ μVP ((MulAut.conj w : G →* G).comp
          (M ⊓ N.comap (MulAut.conj w : G →* G)).subtype) hVP)⁻¹ *
        (conjModulusCharacter _ μV' (M ⊓ N.comap (MulAut.conj w : G →* G)).subtype hV')⁻¹ *
        conjModulusCharacter _ μU' ((MulAut.conj w : G →* G).comp
          (M ⊓ N.comap (MulAut.conj w : G →* G)).subtype) hU') m : ℝ≥0) : ℝ) : ℂ) <| by
    rw [Complex.ofReal_ne_zero, NNReal.coe_ne_zero, Ne, NNReal.sqrt_eq_zero]
    exact Units.ne_zero _
  map_one' := by simp only [map_one, Units.val_one, NNReal.sqrt_one, NNReal.coe_one,
    Complex.ofReal_one, Units.mk0_one]
  map_mul' a b := Units.ext <| by
    simp only [map_mul, Units.val_mul, NNReal.sqrt_mul, NNReal.coe_mul, Complex.ofReal_mul,
      Units.val_mk0]

end Modulus

end Subgroup
