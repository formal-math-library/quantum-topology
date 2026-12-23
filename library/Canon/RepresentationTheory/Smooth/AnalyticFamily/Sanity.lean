import Canon.RepresentationTheory.Smooth.AnalyticFamily
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
import Mathlib.AlgebraicGeometry.Modules.Presheaf
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.GroupTheory.Perm.Fin

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

noncomputable section

namespace SheafOfModules

/-- `ℝ` (as `Multiplicative ℝ`) is outside Casselman's regime: it has no compact open subgroup. -/
theorem not_compactOpenBasis_real : ¬ Subgroup.CompactOpenBasis (Multiplicative ℝ) := fun h => by
  obtain ⟨K, ⟨hKo, hKc⟩, -⟩ := h.mem_iff.1 Filter.univ_mem
  have : PreconnectedSpace (Multiplicative ℝ) := inferInstanceAs (PreconnectedSpace ℝ)
  have hK : (K : Set (Multiplicative ℝ)) = Set.univ :=
    IsClopen.eq_univ ⟨K.isClosed_of_isOpen hKo, hKo⟩ ⟨1, K.one_mem⟩
  exact noncompact_univ (Multiplicative ℝ) (hK ▸ hKc)

namespace SignExample

/-- The symmetric group `S₃`, with the discrete topology. -/
def S3 : Type := Equiv.Perm (Fin 3)

instance : Group S3 := inferInstanceAs (Group (Equiv.Perm (Fin 3)))

instance : Finite S3 := inferInstanceAs (Finite (Equiv.Perm (Fin 3)))

instance : TopologicalSpace S3 := ⊥

instance : DiscreteTopology S3 := ⟨rfl⟩

/-- The affine line `𝔸¹_ℂ = Spec ℂ[t]`. -/
abbrev affineLine : AlgebraicGeometry.Scheme.{0} :=
  AlgebraicGeometry.Spec (CommRingCat.of (Polynomial ℂ))

/-- The structure sheaf `𝒪_X` of the affine line, as a sheaf of rings. -/
abbrev structureSheaf : Sheaf (Opens.grothendieckTopology affineLine) RingCat.{0} :=
  affineLine.ringCatSheaf

/-- The free sheaf of modules `𝒪_X^{⊕ 1}` on the affine line. -/
abbrev lineSheaf : SheafOfModules.{0} structureSheaf :=
  SheafOfModules.free (Fin 1)

/-- `2` is a unit in every ring of sections of `𝒪_X` (a `ℂ`-algebra). -/
theorem isUnit_two_sections (U : (Opens affineLine)ᵒᵖ) : IsUnit (2 : structureSheaf.obj.obj U) := by
  let f : ℂ →+* affineLine.presheaf.obj U :=
    (affineLine.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op).hom.comp
      ((AlgebraicGeometry.Scheme.ΓSpecIso _).inv.hom.comp Polynomial.C)
  have h := (IsUnit.mk0 (2 : ℂ) two_ne_zero).map f
  rw [map_ofNat] at h
  exact h

/-- Morphisms of `𝒪_X`-modules are `2`-torsion free: `φ + φ = 0` forces `φ = 0`. -/
theorem eq_zero_of_add_self {M N : SheafOfModules.{0} structureSheaf} (φ : M ⟶ N)
    (h : φ + φ = 0) : φ = 0 := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  ext x
  have hx := congrArg (fun ψ : M ⟶ N => ψ.val.app U x) h
  simp only [SheafOfModules.add_val, PresheafOfModules.add_app] at hx
  obtain ⟨u, hu⟩ := isUnit_two_sections U
  have h0 : (0 : M ⟶ N).val.app U x = 0 := rfl
  rw [h0] at hx ⊢
  calc φ.val.app U x = ((↑u⁻¹ : structureSheaf.obj.obj U) * ↑u) • φ.val.app U x := by
        rw [Units.inv_mul, one_smul]
    _ = (↑u⁻¹ : structureSheaf.obj.obj U) • (φ.val.app U x + φ.val.app U x) := by
        rw [mul_smul, hu, two_smul]
    _ = 0 := by rw [show φ.val.app U x + φ.val.app U x = 0 from hx, smul_zero]

/-- The sign character of `S₃` acting on `𝒪_X`: `π(g) = sgn(g) · 1`. -/
def signAction : S3 →* End lineSheaf :=
  (Units.coeHom (End lineSheaf)).comp
    ((Units.map (Int.castRingHom (End lineSheaf)).toMonoidHom).comp
      (Equiv.Perm.sign : Equiv.Perm (Fin 3) →* ℤˣ))

/-- `π(τ) = -1` for the transposition `τ = (0 1)`. -/
theorem signAction_swap : End.asHom (signAction (Equiv.swap (0 : Fin 3) 1)) = -𝟙 lineSheaf := by
  have hs : (Equiv.Perm.sign : Equiv.Perm (Fin 3) →* ℤˣ) (Equiv.swap (0 : Fin 3) 1) = -1 :=
    Equiv.Perm.sign_swap (by decide)
  change (((Equiv.Perm.sign : Equiv.Perm (Fin 3) →* ℤˣ) (Equiv.swap (0 : Fin 3) 1) : ℤ) :
    End lineSheaf) = _
  rw [hs, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
  rfl

end SignExample

/-- Non-instance: a group outside Casselman's regime (`ℝ`) has no holomorphic sheaf of admissible
representations over any ringed space, not even the zero sheaf over the empty space.
Catalogue: nt-def-holomorphic-sheaf-of-admissible-representations-analytic-fam-sanity-1. -/
theorem isEmpty_holomorphicAdmissibleSheaf_real {X : TopCat.{0}}
    (R : Sheaf (Opens.grothendieckTopology X) RingCat.{0}) :
    IsEmpty (HolomorphicAdmissibleSheaf R (Multiplicative ℝ)) :=
  ⟨fun F => not_compactOpenBasis_real F.compactOpenBasis⟩

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

/-- Characterisation ((a) with the regime): every section is, near each point, fixed by a compact
open subgroup inside any prescribed neighbourhood of `1`.
Catalogue: nt-def-holomorphic-sheaf-of-admissible-representations-analytic-fam-sanity-2. -/
theorem HolomorphicAdmissibleSheaf.exists_small_fixing {G : Type u} [Group G] [TopologicalSpace G]
    (F : HolomorphicAdmissibleSheaf R G) (U : Opens X) (s : F.sheaf.val.obj (op U)) (x : X)
    (hx : x ∈ U) (O : Set G) (hO : O ∈ nhds (1 : G)) :
    ∃ (W : Opens X) (hWU : W ≤ U), x ∈ W ∧ ∃ K : Subgroup G, IsCompact (K : Set G) ∧
      IsOpen (K : Set G) ∧ (K : Set G) ⊆ O ∧ ∀ k ∈ K,
        (Hom.val (F.act k)).app (op W) (F.sheaf.val.map (homOfLE hWU).op s) =
          F.sheaf.val.map (homOfLE hWU).op s := by
  obtain ⟨W, hWU, hxW, K, -, hKo, hK⟩ := F.locallyFixed U s x hx
  obtain ⟨K', ⟨hK'o, hK'c⟩, hK'⟩ :=
    F.compactOpenBasis.mem_iff.1 (Filter.inter_mem hO (hKo.mem_nhds K.one_mem))
  exact ⟨W, hWU, hxW, K', hK'c, hK'o, fun y hy => (hK' hy).1, fun k hk => hK k (hK' hk).2⟩

/-- Characterisation ((b)): every `V^K`, `K` compact open, is quasi-coherent.
Catalogue: nt-def-holomorphic-sheaf-of-admissible-representations-analytic-fam-sanity-3. -/
theorem HolomorphicAdmissibleSheaf.isQuasicoherent_fixedSubsheaf {G : Type u} [Group G]
    [TopologicalSpace G] (F : HolomorphicAdmissibleSheaf R G) (K : Subgroup G)
    (hc : IsCompact (K : Set G)) (ho : IsOpen (K : Set G)) :
    (fixedSubsheaf F.act K).IsQuasicoherent := by
  have := F.isFinitePresentation K hc ho
  infer_instance

/-- For the trivial action, `V^K = V` (the inclusion `V^K → V` is an isomorphism).
Catalogue: nt-def-holomorphic-sheaf-of-admissible-representations-analytic-fam-sanity-4. -/
theorem isIso_fixedSubsheaf_ι_one {G : Type u} [Group G] (V : SheafOfModules.{u} R)
    (K : Subgroup G) : IsIso (kernel.ι _ : fixedSubsheaf (1 : G →* End V) K ⟶ V) :=
  kernel.ι_of_zero (Pi.hom_ext _ _ fun k => by
    simp only [Pi.lift_π, MonoidHom.one_apply, End.asHom, End.one_def, sub_self, zero_comp])

/-- Characterisation: `V^K ⟶ V` lands in the `K`-fixed part, `ι ≫ π(k) = ι` for `k ∈ K`.
Catalogue: nt-def-holomorphic-sheaf-of-admissible-representations-analytic-fam-sanity-5. -/
theorem fixedSubsheafι_comp_act {G : Type u} [Group G] {V : SheafOfModules.{u} R}
    (act : G →* End V) (K : Subgroup G) {k : G} (hk : k ∈ K) :
    fixedSubsheafι act K ≫ End.asHom (act k) =
      kernel.ι (Pi.lift fun k : K => End.asHom (act k) - 𝟙 V) := by
  have h := congrArg (· ≫ Pi.π _ (⟨k, hk⟩ : K))
    (kernel.condition (Pi.lift fun k : K => End.asHom (act k) - 𝟙 V))
  simp only [Category.assoc, Pi.lift_π, zero_comp, Preadditive.comp_sub, Category.comp_id] at h
  exact sub_eq_zero.1 h

/-- For the trivial action the inclusion `V^K ⟶ V` is an isomorphism.
Catalogue: nt-def-holomorphic-sheaf-of-admissible-representations-analytic-fam-sanity-6. -/
theorem isIso_fixedSubsheafι_one {G : Type u} [Group G] (V : SheafOfModules.{u} R)
    (K : Subgroup G) : IsIso (fixedSubsheafι (1 : G →* End V) K) :=
  isIso_fixedSubsheaf_ι_one V K

/-- Characterisation (stalks): every germ of `V` at `x` is fixed by a compact open subgroup.
Catalogue: nt-def-holomorphic-sheaf-of-admissible-representations-analytic-fam-sanity-7. -/
theorem HolomorphicAdmissibleSheaf.stalk_locallyFixed {G : Type u} [Group G] [TopologicalSpace G]
    (F : HolomorphicAdmissibleSheaf R G) (x : X)
    (s : TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (X := X) F.sheaf.val.presheaf x) :
    ∃ K : Subgroup G, IsCompact (K : Set G) ∧ IsOpen (K : Set G) ∧ ∀ k ∈ K,
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        ((PresheafOfModules.toPresheaf R.obj).map (F.act k).val) s = s := by
  obtain ⟨U, hxU, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ s
  obtain ⟨W, hWU, hxW, K, hKc, hKo, hK⟩ := F.locallyFixed U t x hxU
  refine ⟨K, hKc, hKo, fun k hk => ?_⟩
  rw [← TopCat.Presheaf.germ_res_apply _ (homOfLE hWU) x hxW t]
  exact (TopCat.Presheaf.stalkFunctor_map_germ_apply (F := F.sheaf.val.presheaf)
    (G := F.sheaf.val.presheaf) W x hxW _ _).trans (congrArg _ (hK k hk))

section Fibre

variable {G : Type} [Group G] [TopologicalSpace G] {X : TopCat.{0}}
  {R : Sheaf (Opens.grothendieckTopology X) RingCat.{0}}

/-- Sections of `V` over `U`, a `ℂ`-module through `φ : ℂ →+* R(U)`. -/
abbrev secModule (V : SheafOfModules.{0} R) (U : Opens X) (φ : ℂ →+* R.obj.obj (op U)) :
    Module ℂ (V.val.obj (op U)) :=
  Module.compHom _ φ

/-- `G` acting on `Γ(U, V)` through `act`, `ℂ`-linearly. -/
def secRep (V : SheafOfModules.{0} R) (act : G →* End V) (U : Opens X)
    (φ : ℂ →+* R.obj.obj (op U)) :
    @Representation ℂ G (V.val.obj (op U)) _ _ _ (secModule V U φ) :=
  letI := secModule V U φ
  { toFun := fun g =>
      { toFun := fun s => (act g).val.app (op U) s
        map_add' := fun a b => map_add _ a b
        map_smul' := fun c s => ((act g).val.app (op U)).hom.map_smul (φ c) s }
    map_one' := LinearMap.ext fun s => by rw [map_one]; rfl
    map_mul' := fun g h => LinearMap.ext fun s => by rw [map_mul]; rfl }

/-- Test (fibre admissible, smooth half), at a one-point base with `R(pt) ≅ ℂ`, where the fibre is
the space of global sections: `G` is in Casselman's regime and `G` acts smoothly on `Γ(pt, V)`.
Catalogue: nt-def-holomorphic-sheaf-of-admissible-representations-analytic-fam-sanity-8. -/
theorem HolomorphicAdmissibleSheaf.isSmooth_secRep_point
    (R : Sheaf (Opens.grothendieckTopology (TopCat.of PUnit.{1})) RingCat.{0})
    (e : ℂ ≃+* R.obj.obj (op ⊤)) (F : HolomorphicAdmissibleSheaf R G) :
    letI := secModule F.sheaf ⊤ e.toRingHom
    Subgroup.CompactOpenBasis G ∧ (secRep F.sheaf F.act ⊤ e.toRingHom).IsSmooth := by
  refine ⟨F.compactOpenBasis, fun v => ?_⟩
  obtain ⟨W, hWU, hxW, K, -, hKo, hK⟩ := F.locallyFixed ⊤ v PUnit.unit trivial
  obtain rfl : W = ⊤ := top_unique fun x _ => by
    rwa [Subsingleton.elim x PUnit.unit]
  refine ⟨K, hKo, fun k hk => ?_⟩
  have h := hK k hk
  rw [show homOfLE hWU = 𝟙 _ from rfl, op_id, PresheafOfModules.map_id] at h
  exact h

end Fibre

variable {P : Type u} [Group P] [TopologicalSpace P]

/-- On the summand of `(N₀, n)` the map `⊕ V → V` is `π(n) - 1`.
Catalogue: nt-con-the-jacquet-module-sheaf-v-n-of-a-holomorphic-sheaf-of-admis-sanity-1. -/
theorem ι_degenerateMap {V : SheafOfModules.{u} R} (act : P →* End V) (N : Subgroup P)
    (N₀ : Subgroup N) (hc : IsCompact (N₀ : Set N)) (ho : IsOpen (N₀ : Set N)) (n : N₀) :
    Sigma.ι (fun _ => V) ⟨⟨N₀, hc, ho⟩, n⟩ ≫ degenerateMap act N =
      End.asHom (act ((n : N) : P)) - 𝟙 V :=
  Sigma.ι_desc _ _

/-- If `N` acts trivially, `V^N = V` (the projection `V → V^N` is an isomorphism).
Catalogue: nt-con-the-jacquet-module-sheaf-v-n-of-a-holomorphic-sheaf-of-admis-sanity-2. -/
theorem isIso_jacquetSheaf_π_one (V : SheafOfModules.{u} R) (N : Subgroup P) :
    IsIso (cokernel.π _ : V ⟶ jacquetSheaf (1 : P →* End V) N) :=
  cokernel.π_of_zero (Sigma.hom_ext _ _ fun j => by
    simp only [degenerateMap, Sigma.ι_desc, MonoidHom.one_apply, End.asHom, End.one_def, sub_self,
      comp_zero])

/-- Test (a non-trivial Jacquet sheaf): for `S₃` acting on `𝒪` of the affine line by the sign and
`N = S₃`, `V^N = 0` (`π(τ) - 1 = -2` is invertible for the transposition `τ = (0 1)`).
Catalogue: nt-con-the-jacquet-module-sheaf-v-n-of-a-holomorphic-sheaf-of-admis-sanity-4. -/
theorem isZero_jacquetSheaf_signAction :
    IsZero (jacquetSheaf SignExample.signAction (⊤ : Subgroup SignExample.S3)) := by
  have hc : IsCompact ((⊤ : Subgroup (⊤ : Subgroup SignExample.S3)) :
      Set (⊤ : Subgroup SignExample.S3)) := (Set.toFinite _).isCompact
  have ho : IsOpen ((⊤ : Subgroup (⊤ : Subgroup SignExample.S3)) :
      Set (⊤ : Subgroup SignExample.S3)) := by
    rw [Subgroup.coe_top]; exact isOpen_univ
  have h0 := ι_degenerateMap SignExample.signAction ⊤ ⊤ hc ho
    ⟨⟨Equiv.swap (0 : Fin 3) 1, trivial⟩, trivial⟩
  erw [SignExample.signAction_swap] at h0
  have h := congrArg (· ≫ cokernel.π (degenerateMap SignExample.signAction ⊤)) h0
  simp only [Category.assoc, cokernel.condition, comp_zero, Preadditive.sub_comp,
    Preadditive.neg_comp, Category.id_comp] at h
  exact IsZero.of_epi_eq_zero _ (SignExample.eq_zero_of_add_self _ (by
    rw [← neg_eq_zero, neg_add']; exact h.symm))

/-- Characterisation: the action of `pN ∈ P/N` on `V^N` is induced by `π(p)`:
`π ≫ ρ(pN) = π(p) ≫ π` for the projection `π : V → V^N`.
Catalogue: nt-con-the-jacquet-module-sheaf-v-n-of-a-holomorphic-sheaf-of-admis-sanity-3. -/
theorem jacquetSheafAction_mk {V : SheafOfModules.{u} R} (act : P →* End V) (N : Subgroup P)
    [N.Normal]
    (hN : ∀ n : N, ∃ N₀ : Subgroup N, IsCompact (N₀ : Set N) ∧ IsOpen (N₀ : Set N) ∧ n ∈ N₀)
    (p : P) :
    cokernel.π (degenerateMap act N) ≫ jacquetSheafAction act N hN (p : P ⧸ N) =
      (act p : V ⟶ V) ≫ cokernel.π (degenerateMap act N) := by
  simp only [jacquetSheafAction, QuotientGroup.lift_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    cokernel.π_desc]

end SheafOfModules

namespace TopologicalSpace.Opens

/-- `z ↦ z⁻¹` is an analytic function on `ℂˣ` (it is not a polynomial in `z`).
Catalogue: nt-con-universal-unramified-principal-series-sheaf-sanity-7. -/
theorem inv_mem_analyticFunctions :
    (fun z : (⊤ : Opens (Unit → ℂˣ)) => (((z.1 ())⁻¹ : ℂˣ) : ℂ)) ∈
      (⊤ : Opens (Unit → ℂˣ)).analyticFunctions :=
  ⟨fun w => (w ())⁻¹, fun w ⟨u, _, hu⟩ => by
      subst hu
      exact AnalyticAt.inv (f := fun w : Unit → ℂ => w ())
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Unit => ℂ) ()).analyticAt _)
        (Units.ne_zero _),
    fun z => by simp only [Units.val_inv_eq_inv_val]⟩

/-- Restricting `z ↦ z⁻¹` from `ℂˣ` to `Y` gives `z ↦ z⁻¹` on `Y`.
Catalogue: nt-con-universal-unramified-principal-series-sheaf-sanity-8. -/
theorem analyticPresheaf_map_inv (Y : Opens (Unit → ℂˣ)) (z : Y) :
    (((analyticPresheaf Unit).map (homOfLE (le_top : Y ≤ ⊤)).op).hom
      (⟨_, inv_mem_analyticFunctions⟩ : (⊤ : Opens (Unit → ℂˣ)).analyticFunctions) :
        Y.analyticFunctions).1 z = (((z.1 ())⁻¹ : ℂˣ) : ℂ) :=
  rfl

end TopologicalSpace.Opens

namespace Subgroup

/-- The coordinate `Multiplicative ℤ → ℤ^{Unit}` (helper for the examples). -/
def ordZ : Multiplicative ℤ →* Multiplicative (Unit → ℤ) where
  toFun m := Multiplicative.ofAdd fun _ => Multiplicative.toAdd m
  map_one' := rfl
  map_mul' _ _ := rfl

/-- `ord` for `P = ⊤ ≤ ℤ`, `N = ⊥` (helper for the examples). -/
def ordTop : (⊤ : Subgroup (Multiplicative ℤ)) ⧸ (⊥ : Subgroup (⊤ : Subgroup (Multiplicative ℤ)))
    →* Multiplicative (Unit → ℤ) :=
  QuotientGroup.lift ⊥ (ordZ.comp (⊤ : Subgroup (Multiplicative ℤ)).subtype) bot_le

instance : LocallyCompactSpace (⊤ : Subgroup (Multiplicative ℤ)) :=
  ⟨fun x _ hn => ⟨{x}, (isOpen_discrete _).mem_nhds rfl,
    Set.singleton_subset_iff.2 (mem_of_mem_nhds hn), isCompact_singleton⟩⟩

/-- `χ_z(m) = z^{ord m}`, so `χ_z(-1) = z⁻¹` on `ℤ` with `ord = id`.
Catalogue: nt-con-universal-unramified-principal-series-sheaf-sanity-1. -/
theorem unramifiedCharacter_ordZ_neg_one (z : ℂˣ) :
    ordZ.unramifiedCharacter (fun _ => z) (Multiplicative.ofAdd (-1)) = z⁻¹ := by
  show ∏ _i : Unit, z ^ (-1 : ℤ) = z⁻¹
  simp

/-- Non-instance: on `G = P = ℤ`, `N = 1`, `σ = 1`, `X = ℂˣ`, the constant function `1` is not a
section of `I_σ`: (a) at `p = 1` would force `δ^{1/2}(1) z = 1` for every `z ∈ ℂˣ`.
Catalogue: nt-con-universal-unramified-principal-series-sheaf-sanity-2. -/
theorem one_not_mem_unramifiedPrincipalSeriesSections :
    (fun _ _ => (1 : ℂ)) ∉ (⊤ : Subgroup (Multiplicative ℤ)).unramifiedPrincipalSeriesSections ⊥
      (Representation.trivial ℂ _ ℂ) ordTop (⊤ : Opens (Unit → ℂˣ)) := by
  rintro ⟨ha, -, -⟩
  let p : (⊤ : Subgroup (Multiplicative ℤ)) := ⟨Multiplicative.ofAdd 1, trivial⟩
  have key (z : (⊤ : Opens (Unit → ℂˣ))) : (1 : ℂ) =
      ((MeasureTheory.Measure.sqrtModularCharacter (⊤ : Subgroup (Multiplicative ℤ)) p : ℂˣ) : ℂ) *
        (z.1 () : ℂ) := by
    have h := ha z p 1
    have hχ : ordTop.unramifiedCharacter z.1 (QuotientGroup.mk p) = z.1 () := by
      show ∏ i : Unit, z.1 i ^ (1 : ℤ) = z.1 ()
      simp
    change (1 : ℂ) = ((MeasureTheory.Measure.sqrtModularCharacter (⊤ : Subgroup (Multiplicative ℤ))
      p : ℂˣ) : ℂ) • (((ordTop.unramifiedCharacter z.1 (QuotientGroup.mk p) : ℂˣ) : ℂ) • (1 : ℂ))
      at h
    rw [hχ, smul_eq_mul, smul_eq_mul, mul_one] at h
    exact h
  have h₁ := key ⟨fun _ => 1, trivial⟩
  have h₂ := key ⟨fun _ => Units.mk0 2 two_ne_zero, trivial⟩
  simp only [Units.val_one, mul_one, Units.val_mk0] at h₁ h₂
  rw [← h₁] at h₂
  norm_num at h₂

instance : LocallyCompactSpace (⊥ : Subgroup (Multiplicative ℤ)) :=
  ⟨fun x _ hn => ⟨{x}, (isOpen_discrete _).mem_nhds rfl,
    Set.singleton_subset_iff.2 (mem_of_mem_nhds hn), isCompact_singleton⟩⟩

/-- The section `(χ_z, g) ↦ z` of `I_1` over `ℂˣ`, `G = ℤ`, `P = 1` (helper for the examples). -/
def coordSection : ((⊥ : Subgroup (Multiplicative ℤ)).unramifiedPrincipalSeriesPresheaf ⊥
    (Representation.trivial ℂ _ ℂ) (1 : _ →* Multiplicative (Unit → ℤ))).obj (op ⊤) :=
  (⟨fun z _ => (z.1 () : ℂ), fun z p g => by rw [Subsingleton.elim p 1, map_one]; rfl,
    ⟨⊤, isOpen_univ, fun _ _ _ _ => rfl⟩, fun _ ℓ => ⟨fun w => w () * ℓ 1, fun w _ =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Unit => ℂ) ()).analyticAt _).mul
        analyticAt_const, fun z => by
      show ℓ (z.1 () : ℂ) = (z.1 () : ℂ) * ℓ 1
      rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]⟩⟩ :
    (⊥ : Subgroup (Multiplicative ℤ)).unramifiedPrincipalSeriesSections ⊥
      (Representation.trivial ℂ _ ℂ) (1 : _ →* Multiplicative (Unit → ℤ)) ⊤)

/-- Test (restriction and the `𝒪`-module structure of `I_σ`): restricting `z⁻¹ • s` to `Y`,
for the section `s(χ_z, g) = z`, gives the constant `1`.
Catalogue: nt-con-universal-unramified-principal-series-sheaf-sanity-9. -/
theorem unramifiedPrincipalSeriesPresheaf_map_smul_coordSection (Y : Opens (Unit → ℂˣ)) (z : Y)
    (g : Multiplicative ℤ) :
    ((((⊥ : Subgroup (Multiplicative ℤ)).unramifiedPrincipalSeriesPresheaf ⊥
      (Representation.trivial ℂ _ ℂ) (1 : _ →* Multiplicative (Unit → ℤ))).map
        (homOfLE (le_top : Y ≤ ⊤)).op).hom
      ((⟨_, Opens.inv_mem_analyticFunctions⟩ : (⊤ : Opens (Unit → ℂˣ)).analyticFunctions) •
        (show (⊥ : Subgroup (Multiplicative ℤ)).unramifiedPrincipalSeriesSections ⊥
          (Representation.trivial ℂ _ ℂ) (1 : _ →* Multiplicative (Unit → ℤ)) ⊤ from
            coordSection)) :
      (⊥ : Subgroup (Multiplicative ℤ)).unramifiedPrincipalSeriesSections ⊥
        (Representation.trivial ℂ _ ℂ) (1 : _ →* Multiplicative (Unit → ℤ)) Y).1 z g = 1 := by
  change (((z.1 ())⁻¹ : ℂˣ) : ℂ) * (z.1 () : ℂ) = 1
  rw [Units.inv_mul]

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {U : Type*} [AddCommGroup U] [Module ℂ U] {P : Subgroup G} [LocallyCompactSpace P]
  {N : Subgroup P} [N.Normal] {σ : Representation ℂ (P ⧸ N) U} {ι : Type*} [Fintype ι]
  {ord : P ⧸ N →* Multiplicative (ι → ℤ)} {X : Opens (ι → ℂˣ)}

/-- Agreement: for `G` in Casselman's regime, the value of a section
at `χ_z` lies in `i_P^G σχ_z` (`Subgroup.normalizedInduction N (σ.twist χ_z)`).
Catalogue: nt-con-universal-unramified-principal-series-sheaf-sanity-3. -/
theorem mem_smoothInductionSpace_of_mem_unramifiedPrincipalSeriesSections
    (hG : Subgroup.CompactOpenBasis G) {f : X → G → U}
    (hf : f ∈ P.unramifiedPrincipalSeriesSections N σ ord X) (z : X) :
    f z ∈ P.smoothInductionSpace
      (P.normalizedInducingRep N (σ.twist (ord.unramifiedCharacter z))) := by
  obtain ⟨ha, ⟨K, hK, hb⟩, -⟩ := hf
  obtain ⟨K', ⟨hK'o, hK'c⟩, hK'⟩ := hG.mem_iff.1 (hK.mem_nhds K.one_mem)
  exact Submodule.mem_iSup_of_mem ⟨K', hK'c, hK'o⟩
    ⟨fun p g => ha z p g, fun g k hk => hb z g k (hK' hk)⟩

/-- Agreement: evaluation at `χ_z` intertwines `R_g` on `Γ(X, I_σ)` with `i_P^G σχ_z (g)`.
Catalogue: nt-con-universal-unramified-principal-series-sheaf-sanity-4. -/
theorem unramifiedPrincipalSeriesAction_eval (hG : Subgroup.CompactOpenBasis G)
    (f : P.unramifiedPrincipalSeriesSections N σ ord X) (g : G) (z : X) :
    (P.unramifiedPrincipalSeriesAction N σ ord X g f).1 z =
      (P.normalizedInduction N (σ.twist (ord.unramifiedCharacter z)) g
        ⟨f.1 z, mem_smoothInductionSpace_of_mem_unramifiedPrincipalSeriesSections hG f.2 z⟩).1 :=
  rfl

/-- Characterisation ((b), uniform in `χ`): every section of `I_σ` over `X` is fixed by `R_k` for
all `k` in one open subgroup.
Catalogue: nt-con-universal-unramified-principal-series-sheaf-sanity-5. -/
theorem exists_isOpen_fixing_unramifiedPrincipalSeriesAction
    (f : P.unramifiedPrincipalSeriesSections N σ ord X) :
    ∃ K : Subgroup G, IsOpen (K : Set G) ∧
      ∀ k ∈ K, P.unramifiedPrincipalSeriesAction N σ ord X k f = f := by
  obtain ⟨-, ⟨K, hK, hb⟩, -⟩ := f.2
  exact ⟨K, hK, fun k hk => Subtype.ext (funext fun z => funext fun x => hb z x k hk)⟩

/-- Characterisation ((c)): each coordinate `χ ↦ ℓ(f(χ, g))` of a section is continuous on `X`.
Catalogue: nt-con-universal-unramified-principal-series-sheaf-sanity-6. -/
theorem continuous_of_mem_unramifiedPrincipalSeriesSections {f : X → G → U}
    (hf : f ∈ P.unramifiedPrincipalSeriesSections N σ ord X) (g : G) (ℓ : Module.Dual ℂ U) :
    Continuous fun z : X => ℓ (f z g) := by
  obtain ⟨-, -, hc⟩ := hf
  obtain ⟨F, hF, hFf⟩ := hc g ℓ
  have he : Continuous fun z : X => fun i => ((z.1 i : ℂˣ) : ℂ) :=
    continuous_pi fun i =>
      Units.continuous_val.comp ((continuous_apply i).comp continuous_subtype_val)
  rw [funext hFf]
  exact hF.continuousOn.comp_continuous he fun z => ⟨z.1, z.2, rfl⟩

/-- Test (Prop. 3.4.1, evaluation-surjectivity half): if `G = P K₀` with `K₀` an open subgroup
on whose elements of `P` the coordinates `ord` vanish, every vector `φ` of `i_P^G σχ_z` is the
value at `χ_z` of a section of `I_σ` over `X`, namely `f(χ, pk) = (χχ_z⁻¹)(p) φ(pk)`.
Catalogue: nt-con-universal-unramified-principal-series-sheaf-sanity-10. -/
theorem exists_mem_unramifiedPrincipalSeriesSections_eq (K₀ : Subgroup G)
    (hK₀ : IsOpen (K₀ : Set G)) (hPK : ∀ g : G, ∃ p : P, ∃ k ∈ K₀, g = p * k)
    (hord : ∀ p : P, (p : G) ∈ K₀ → ord (QuotientGroup.mk p) = 1) (z : X) {φ : G → U}
    (hφ : φ ∈ P.smoothInductionSpace
      (P.normalizedInducingRep N (σ.twist (ord.unramifiedCharacter z)))) :
    ∃ f ∈ P.unramifiedPrincipalSeriesSections N σ ord X, f z = φ := by
  obtain ⟨hφa, K, hK, hφb⟩ : (∀ (p : P) (g : G), φ (p * g) =
      P.normalizedInducingRep N (σ.twist (ord.unramifiedCharacter z)) p (φ g)) ∧
      ∃ K : Subgroup G, IsOpen (K : Set G) ∧ ∀ g, ∀ k ∈ K, φ (g * k) = φ g := by
    refine Submodule.iSup_induction _ (motive := fun φ => (∀ (p : P) (g : G), φ (p * g) =
      P.normalizedInducingRep N (σ.twist (ord.unramifiedCharacter z)) p (φ g)) ∧
      ∃ K : Subgroup G, IsOpen (K : Set G) ∧ ∀ g, ∀ k ∈ K, φ (g * k) = φ g) hφ
      (fun K φ hφ => ⟨hφ.1, K.1, K.2.2, hφ.2⟩)
      ⟨fun _ _ => by simp only [Pi.zero_apply, map_zero], ⊤, isOpen_univ, fun _ _ _ => rfl⟩ ?_
    rintro φ ψ ⟨ha, K, hK, hb⟩ ⟨ha', K', hK', hb'⟩
    exact ⟨fun p g => by simp only [Pi.add_apply, ha, ha', map_add], K ⊓ K',
      by rw [coe_inf]; exact hK.inter hK', fun g k hk => by
        simp only [Pi.add_apply, hb g k (mem_inf.1 hk).1, hb' g k (mem_inf.1 hk).2]⟩
  choose pr kr hkr hg using hPK
  let n : G → Multiplicative (ι → ℤ) := fun g => ord (QuotientGroup.mk (pr g))
  have hn (p : P) (k : G) (hk : k ∈ K₀) : n (p * k) = ord (QuotientGroup.mk p) := by
    have he : (((pr (p * k))⁻¹ * p : P) : G) = kr (p * k) * k⁻¹ := by
      rw [coe_mul, coe_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hg, mul_inv_cancel_right]
    have h := hord _ (he ▸ K₀.mul_mem (hkr _) (K₀.inv_mem hk))
    rwa [QuotientGroup.mk_mul, QuotientGroup.mk_inv, map_mul, map_inv, inv_mul_eq_one] at h
  have hnp (p : P) (g : G) : n (p * g) = ord (QuotientGroup.mk p) * n g := by
    have h := hn (p * pr g) (kr g) (hkr g)
    rwa [coe_mul, mul_assoc, ← hg, QuotientGroup.mk_mul, map_mul] at h
  have hnk (g k : G) (hk : k ∈ K₀) : n (g * k) = n g := by
    have h := hn (pr g) (kr g * k) (K₀.mul_mem (hkr g) hk)
    rwa [← mul_assoc, ← hg] at h
  let μ (w : ι → ℂˣ) := (MonoidHom.id (Multiplicative (ι → ℤ))).unramifiedCharacter w
  have hμ (w : ι → ℂˣ) (m : Multiplicative (ι → ℤ)) :
      ((μ w m : ℂˣ) : ℂ) = ∏ i, (w i : ℂ) ^ (Multiplicative.toAdd m i) := by
    simp only [μ, MonoidHom.unramifiedCharacter, MonoidHom.id_apply, MonoidHom.coe_mk,
      OneHom.coe_mk, Units.coe_prod, Units.val_zpow_eq_zpow_val]
  have hρ (w : ι → ℂˣ) (p : P) (v : U) :
      P.normalizedInducingRep N (σ.twist (ord.unramifiedCharacter w)) p v =
        ((MeasureTheory.Measure.sqrtModularCharacter P p : ℂˣ) : ℂ) •
          (((μ w (ord (QuotientGroup.mk p)) : ℂˣ) : ℂ) • σ (QuotientGroup.mk p) v) := rfl
  refine ⟨fun w g => ((μ w.1 (n g) * (μ z.1 (n g))⁻¹ : ℂˣ) : ℂ) • φ g,
    ⟨fun w p g => ?_, ⟨K ⊓ K₀, by rw [coe_inf]; exact hK.inter hK₀, fun w g k hk => ?_⟩,
      fun g ℓ => ?_⟩, funext fun g => by simp only [mul_inv_cancel, Units.val_one, one_smul]⟩
  · beta_reduce
    rw [hφa]
    simp only [hρ, map_smul, smul_smul, hnp, map_mul]
    congr 1
    simp only [Units.val_mul, Units.val_inv_eq_inv_val]
    field_simp
  · beta_reduce
    rw [hnk g k (mem_inf.1 hk).2, hφb g k (mem_inf.1 hk).1]
  · refine ⟨fun w => ℓ (φ g) * ((μ z.1 (n g))⁻¹ : ℂˣ) *
      ∏ i, w i ^ (Multiplicative.toAdd (n g) i), fun w ⟨u, _, hu⟩ => ?_, fun w => ?_⟩
    · subst hu
      exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ =>
        AnalyticAt.zpow (f := fun w : ι → ℂ => w i)
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i).analyticAt _)
          (Units.ne_zero _))
    · beta_reduce
      rw [map_smul, smul_eq_mul, Units.val_mul, hμ]
      ring

end Subgroup

