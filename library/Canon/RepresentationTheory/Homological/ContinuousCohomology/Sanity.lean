import Canon.RepresentationTheory.Homological.ContinuousCohomology
import Mathlib.Topology.Algebra.Algebra
import Mathlib.Analysis.Normed.Module.Basic

open CategoryTheory Limits

namespace ProfiniteRep.Sanity

variable (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G]

/-- `ℤ_[p]` acts continuously on `ℚ_[p]` (helper for the non-instance below). -/
instance : ContinuousSMul ℤ_[p] ℚ_[p] :=
  continuousSMul_of_algebraMap _ _ continuous_subtype_val

/-- Non-instance: `ℚ_p` with trivial `G`-action is not a profinite module (it is not compact),
although it is Hausdorff, totally disconnected and locally compact. -/
theorem padic_not_isProfinite :
    ¬ (TopRep.of (ContRepresentation.trivial ℤ_[p] G ℚ_[p])).IsProfinite := fun h =>
  not_compactSpace_iff.2 (inferInstance : NoncompactSpace ℚ_[p]) h.compactSpace

/-- The infinite product `∏_ℕ ℤ_p` with trivial `G`-action is a profinite module. -/
theorem pi_padicInt_isProfinite :
    (TopRep.of (ContRepresentation.trivial ℤ_[p] G (ℕ → ℤ_[p]))).IsProfinite := by
  constructor <;> first
    | infer_instance
    | exact (continuous_snd : Continuous fun q : G × (ℕ → ℤ_[p]) => q.2)

/-- The coefficient module `ℤ_p ∈ C_p(G)` is not a zero object. -/
theorem not_isZero_trivial : ¬ IsZero (trivial p G) := fun h => by
  have h1 : (1 : ℤ_[p]) = 0 :=
    congrArg (fun f : trivial p G ⟶ trivial p G => f.hom.hom (1 : ℤ_[p])) (h.eq_of_src (𝟙 _) 0)
  exact one_ne_zero h1

/-- The augmentation of a projective resolution of a non-zero object is non-zero. -/
theorem π_f_zero_ne_zero {Z : ProfiniteRep ℤ_[p] G} (hZ : ¬ IsZero Z)
    (P : ProjectiveResolution Z) : P.π.f 0 ≠ 0 := by
  intro h
  have hε : Epi (P.π.f 0) := inferInstance
  rw [h] at hε
  exact hZ ((IsZero.of_epi_zero (P.complex.X 0)
    (((HomologicalComplex.single _ (ComplexShape.down ℕ) 0).obj Z).X 0)).of_iso
    (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 Z).symm)

/-- Degenerate case: `H^n_c(G, M) = 0` for every `n` when `M = 0`. -/
theorem isZero_continuousCohomology_of_isZero [HasProjectiveResolution (trivial p G)]
    (M : ProfiniteRep ℤ_[p] G) (hM : IsZero M) (n : ℕ) :
    IsZero (continuousCohomology p G n M) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _
    (ModuleCat.isZero_iff_subsingleton.2 ⟨fun f g => hM.eq_of_tgt f g⟩)

/-- `H^0_c(G, ℤ_p) ≠ 0`: the augmentation `P_0 → ℤ_p` is a non-zero degree-`0` cocycle, and there
are no degree-`0` coboundaries. -/
theorem nontrivial_continuousCohomology_zero_trivial [HasProjectiveResolution (trivial p G)] :
    Nontrivial (continuousCohomology p G 0 (trivial p G)) := by
  let P := (HasProjectiveResolution.out (Z := trivial p G)).some
  let K := (((linearYoneda ℤ_[p] (ProfiniteRep ℤ_[p] G)).obj (trivial p G)).mapHomologicalComplex
    _).obj P.complex.op
  change Nontrivial (K.homology 0)
  rw [← not_subsingleton_iff_nontrivial, ← ModuleCat.isZero_iff_subsingleton]
  intro hK
  have hC : IsZero (K.cycles 0) :=
    hK.of_iso (K.isoHomologyπ 0 0
      (by simp only [ComplexShape.prev, ComplexShape.symm_Rel, ComplexShape.down_Rel,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, exists_const, ↓reduceDIte])
      (K.shape _ _ (by simp only [ComplexShape.symm_Rel, ComplexShape.down_Rel, zero_add,
        one_ne_zero, not_false_eq_true])))
  let e := HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 (trivial p G)
  let x : K.X 0 := P.π.f 0 ≫ e.hom
  let k : ModuleCat.of ℤ_[p] ℤ_[p] ⟶ K.X 0 :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ_[p] _ x)
  have hk : k ≫ K.d 0 1 = 0 := by
    ext
    change (K.d 0 1).hom ((1 : ℤ_[p]) • x) = 0
    rw [one_smul]
    change P.complex.d 1 0 ≫ P.π.f 0 ≫ e.hom = 0
    rw [← Category.assoc, P.complex_d_comp_π_f_zero, zero_comp]
  have hn : (ComplexShape.down ℕ).symm.next 0 = 1 := ComplexShape.next_eq' _
    (by simp only [ComplexShape.symm_Rel, ComplexShape.down_Rel, zero_add])
  have h0 : k = 0 := by
    rw [← K.liftCycles_i k 1 hn hk, hC.eq_of_tgt (K.liftCycles k 1 hn hk) 0, zero_comp]
  have hx : x = 0 := by
    have h1 := congrArg (fun f => f.hom (1 : ℤ_[p])) h0
    change (1 : ℤ_[p]) • x = 0 at h1
    rwa [one_smul] at h1
  exact π_f_zero_ne_zero p G (not_isZero_trivial p G) P
    ((cancel_mono e.hom).1 (hx.trans zero_comp.symm))

/-- Degenerate case: the coinvariants of the trivial module `ℤ_p` are all of `ℤ_p`. -/
theorem coinvariantsKer_trivial : coinvariantsKer p G (trivial p G) = ⊥ :=
  le_bot_iff.1 <| Submodule.topologicalClosure_minimal _
    (Submodule.span_le.2 <| by
      rintro _ ⟨⟨g, m⟩, rfl⟩
      simp only [SetLike.mem_coe, Submodule.mem_bot]
      exact sub_eq_zero.2 rfl)
    (by rw [Submodule.bot_coe]; exact isClosed_singleton)

/-- `H^c_0(G, ℤ_p) ≠ 0`: the augmentation `Q_0 → ℤ_p` induces a map `H^c_0(G, ℤ_p) → ℤ_p` that
is non-zero. -/
theorem nontrivial_continuousHomology_zero_trivial [HasProjectiveResolution (trivial p G)] :
    Nontrivial (continuousHomology p G 0 (trivial p G)) := by
  let Q := (HasProjectiveResolution.out (Z := trivial p G)).some
  let L := ((coinvariantsFunctor p G).mapHomologicalComplex _).obj Q.complex
  change Nontrivial (L.homology 0)
  rw [← not_subsingleton_iff_nontrivial, ← ModuleCat.isZero_iff_subsingleton]
  intro hL
  have hO : IsZero (L.opcycles 0) :=
    hL.of_iso (L.isoHomologyι 0 0 (ComplexShape.next_eq_self' _ _ fun k => by
        simp only [ComplexShape.down_Rel, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          not_false_eq_true])
      (L.shape _ _ (by simp only [ComplexShape.down_Rel, zero_add, one_ne_zero,
        not_false_eq_true]))).symm
  let e := HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 (trivial p G)
  let g : Q.complex.X 0 ⟶ trivial p G := Q.π.f 0 ≫ e.hom
  have hdg : Q.complex.d 1 0 ≫ g = 0 := by
    change Q.complex.d 1 0 ≫ Q.π.f 0 ≫ e.hom = 0
    rw [← Category.assoc, Q.complex_d_comp_π_f_zero, zero_comp]
  have hf : L.d 1 0 ≫ (coinvariantsFunctor p G).map g = 0 := by
    change (coinvariantsFunctor p G).map (Q.complex.d 1 0) ≫ (coinvariantsFunctor p G).map g = 0
    rw [← Functor.map_comp, hdg]
    exact Functor.map_zero _ _ _
  have h0 : (coinvariantsFunctor p G).map g = 0 := by
    have hp : (ComplexShape.down ℕ).prev 0 = 1 := by simp only [ChainComplex.prev, zero_add]
    rw [← L.p_descOpcycles ((coinvariantsFunctor p G).map g) 1 hp hf,
      hO.eq_of_src (L.descOpcycles ((coinvariantsFunctor p G).map g) 1 hp hf) 0]
    exact comp_zero
  have hg : g = 0 := by
    refine ObjectProperty.hom_ext _ (ConcreteCategory.hom_ext _ _ fun y => ?_)
    have h1 := congrArg (fun φ => φ.hom (Submodule.Quotient.mk y)) h0
    change (Submodule.Quotient.mk (g.hom y) :
      (trivial p G).obj ⧸ coinvariantsKer p G (trivial p G)) = 0 at h1
    rw [Submodule.Quotient.mk_eq_zero, coinvariantsKer_trivial, Submodule.mem_bot] at h1
    exact h1
  exact π_f_zero_ne_zero p G (not_isZero_trivial p G) Q
    ((cancel_mono e.hom).1 (hg.trans zero_comp.symm))

/-- A projective resolution of `ℤ_p` of length `n` bounds `cd_p(G)` by `n`. -/
theorem cohomologicalDimension_le (P : ProjectiveResolution (trivial p G)) (n : ℕ)
    (h : ∀ m, n < m → IsZero (P.complex.X m)) : cohomologicalDimension p G ≤ n :=
  iInf_le_of_le P (iInf_le_of_le n (iInf_le_of_le h le_rfl))

/-- Degenerate case: if `ℤ_p` is projective in `C_p(G)` then `cd_p(G) = 0`. -/
theorem cohomologicalDimension_eq_zero_of_projective [Projective (trivial p G)] :
    cohomologicalDimension p G = 0 :=
  le_antisymm ((cohomologicalDimension_le p G (ProjectiveResolution.self (trivial p G)) 0
    fun m hm => HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)).trans_eq Nat.cast_zero)
    zero_le

/-- Lower bound: if `cd_p(G) = 0` then `ℤ_p` is projective in `C_p(G)`. The infimum is attained
by a resolution `P` with `P_m = 0` for `m > 0`; the quasi-isomorphism `P → ℤ_p` between complexes
concentrated in degree `0` is then an isomorphism `P_0 ≅ ℤ_p` in degree `0`. -/
theorem projective_of_cohomologicalDimension_eq_zero (h : cohomologicalDimension p G = 0) :
    Projective (trivial p G) := by
  obtain ⟨P, hP⟩ := iInf_lt_iff.1 (h.trans_lt zero_lt_one)
  obtain ⟨n, hn⟩ := iInf_lt_iff.1 hP
  obtain ⟨hv, hn1⟩ := iInf_lt_iff.1 hn
  obtain rfl : n = 0 := by exact_mod_cast Order.lt_one_iff.1 hn1
  let K := P.complex
  let L := (ChainComplex.single₀ (ProfiniteRep ℤ_[p] G)).obj (trivial p G)
  have hK : K.d 1 0 = 0 := (hv 1 zero_lt_one).eq_of_src _ _
  have hL : L.d 1 0 = 0 :=
    (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)).eq_of_src _ _
  have hK' : K.d 0 0 = 0 := K.shape _ _ (by
    simp only [ComplexShape.down_Rel, zero_add, one_ne_zero, not_false_eq_true])
  have hL' : L.d 0 0 = 0 := L.shape _ _ (by
    simp only [ComplexShape.down_Rel, zero_add, one_ne_zero, not_false_eq_true])
  have := K.isIso_iCycles 0 0 ChainComplex.next_nat_zero hK'
  have := L.isIso_iCycles 0 0 ChainComplex.next_nat_zero hL'
  have := K.isIso_homologyπ 1 0 (by simp only [ChainComplex.prev, zero_add]) hK
  have := L.isIso_homologyπ 1 0 (by simp only [ChainComplex.prev, zero_add]) hL
  have : IsIso (HomologicalComplex.homologyMap P.π 0) :=
    (quasiIsoAt_iff_isIso_homologyMap P.π 0).1 inferInstance
  have : IsIso (HomologicalComplex.cyclesMap P.π 0 ≫ L.homologyπ 0) := by
    rw [← HomologicalComplex.homologyπ_naturality]; infer_instance
  have := IsIso.of_isIso_comp_right (HomologicalComplex.cyclesMap P.π 0) (L.homologyπ 0)
  have : IsIso (K.iCycles 0 ≫ P.π.f 0) := by
    rw [← HomologicalComplex.cyclesMap_i]; infer_instance
  have := IsIso.of_isIso_comp_left (K.iCycles 0) (P.π.f 0)
  exact Projective.of_iso (asIso (P.π.f 0) ≪≫
    HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 (trivial p G)) (P.projective 0)

/-- A virtual Poincaré duality group in dimension `d` has `vcd_p(G) ≤ d`. -/
theorem virtualCohomologicalDimension_le [IsTopologicalGroup G] {d : ℕ}
    (h : IsVirtualPoincareDualityGroup p G d) : virtualCohomologicalDimension p G ≤ d := by
  obtain ⟨H, P, hP, -⟩ := h
  exact iInf_le_of_le H (cohomologicalDimension_le p _ P d hP)

/-- The free-module clause of `IsVirtualPoincareDualityGroup` holds for the trivial group, with
`Λ = ℤ_p` and `x = 1`: every element `m` of every `M ∈ C_p(1)` is the image of `1` under exactly
one map `ℤ_p → M`. -/
theorem trivial_punit_free (M : ProfiniteRep ℤ_[p] PUnit) (m : M.obj) :
    ∃! f : trivial p PUnit ⟶ M, f.hom (1 : ℤ_[p]) = m := by
  refine ⟨⟨TopRep.ofHom ⟨ContinuousLinearMap.toSpanSingleton ℤ_[p] m, fun g => ?_⟩⟩, ?_, ?_⟩
  · rw [Subsingleton.elim g 1, map_one, map_one]
    rfl
  · exact one_smul _ _
  · intro f hf
    refine ObjectProperty.hom_ext _ (ConcreteCategory.hom_ext _ _ fun a => ?_)
    have h1 := f.hom.hom.toContinuousLinearMap.map_smul a (1 : ℤ_[p])
    rw [smul_eq_mul, mul_one] at h1
    exact h1.trans (congrArg (a • ·) hf)

/-- The module `Λ = ℤ_p⟦H⟧` witnessing a virtual Poincaré duality group is not zero, because
`H^d_c(H, Λ) ≅ ℤ_p`. -/
theorem exists_not_isZero_of_isVirtualPoincareDualityGroup [IsTopologicalGroup G] {d : ℕ}
    (h : IsVirtualPoincareDualityGroup p G d) :
    ∃ (H : OpenSubgroup G) (Λ : ProfiniteRep ℤ_[p] (H : Subgroup G)), ¬ IsZero Λ := by
  obtain ⟨H, P, -, Λ, -, -, ⟨e⟩, -⟩ := h
  refine ⟨H, Λ, fun hΛ => ?_⟩
  let _ : HasProjectiveResolution (trivial p (H : Subgroup G)) := ⟨⟨P⟩⟩
  have h0 := ModuleCat.isZero_iff_subsingleton.1
    ((isZero_continuousCohomology_of_isZero p _ Λ hΛ d).of_iso e.symm)
  exact zero_ne_one (Subsingleton.elim (0 : ℤ_[p]) 1)

/-- Restriction of `C_p(G)` along a continuous homomorphism `φ : H → G`. -/
noncomputable def resFunctor {H : Type} [Group H] [TopologicalSpace H] (φ : H →* G)
    (hφ : Continuous φ) : ProfiniteRep ℤ_[p] G ⥤ ProfiniteRep ℤ_[p] H where
  obj M := ⟨TopRep.of (ContRepresentation.ofMonoidHom (M.obj.ρ.toMonoidHom.comp φ)),
    ⟨M.property.compactSpace, M.property.t2Space, M.property.totallyDisconnectedSpace,
      M.property.continuous_action.comp (hφ.prodMap continuous_id)⟩⟩
  map {M N} f := ⟨TopRep.ofHom ⟨f.hom.hom.toContinuousLinearMap,
    fun h => f.hom.hom.isIntertwining' (φ h)⟩⟩

/-- `C_p(G) ≌ C_p(⊤)`, restriction along `↥⊤ ≃ G`. -/
noncomputable def topEquivalence :
    ProfiniteRep ℤ_[p] G ≌ ProfiniteRep ℤ_[p] (⊤ : Subgroup G) where
  functor := resFunctor p G (⊤ : Subgroup G).subtype continuous_subtype_val
  inverse := resFunctor p (⊤ : Subgroup G) Subgroup.topEquiv.symm.toMonoidHom
    (continuous_id.subtype_mk _)
  unitIso := NatIso.ofComponents fun _ => Iso.refl _
  counitIso := NatIso.ofComponents fun _ => Iso.refl _

instance : (topEquivalence p G).functor.Additive where
  map_add := rfl

instance : (topEquivalence p G).functor.PreservesHomology := {}

instance {ι : Type} {c : ComplexShape ι} (K : HomologicalComplex (ProfiniteRep ℤ_[p] G) c) (i : ι)
    [K.HasHomology i] :
    (((topEquivalence p G).functor.mapHomologicalComplex c).obj K).HasHomology i :=
  inferInstanceAs ((K.sc i).map (topEquivalence p G).functor).HasHomology

/-- A projective resolution of `ℤ_p ∈ C_p(G)` transported to `C_p(⊤)`. -/
noncomputable def topResolution (P : ProjectiveResolution (trivial p G)) :
    ProjectiveResolution (trivial p (⊤ : Subgroup G)) where
  complex := ((topEquivalence p G).functor.mapHomologicalComplex _).obj P.complex
  projective n := (topEquivalence p G).functor.projective_obj_of_projective (P.projective n)
  π := ((topEquivalence p G).functor.mapHomologicalComplex _).map P.π ≫
    (HomologicalComplex.singleMapHomologicalComplex _ _ _).hom.app _
  quasiIso := by
    have := HomologicalComplex.quasiIso_map_of_preservesHomology P.π (topEquivalence p G).functor
    have (i : ℕ) : ((HomologicalComplex.single (ProfiniteRep ℤ_[p] G) (ComplexShape.down ℕ) 0 ⋙
        (topEquivalence p G).functor.mapHomologicalComplex (ComplexShape.down ℕ)).obj
          (trivial p G)).HasHomology i :=
      inferInstanceAs ((((topEquivalence p G).functor.mapHomologicalComplex
        (ComplexShape.down ℕ)).obj ((HomologicalComplex.single (ProfiniteRep ℤ_[p] G)
          (ComplexShape.down ℕ) 0).obj (trivial p G))).HasHomology i)
    have (i : ℕ) : (((topEquivalence p G).functor ⋙ HomologicalComplex.single
        (ProfiniteRep ℤ_[p] (⊤ : Subgroup G)) (ComplexShape.down ℕ) 0).obj
          (trivial p G)).HasHomology i :=
      inferInstanceAs (((HomologicalComplex.single (ProfiniteRep ℤ_[p] (⊤ : Subgroup G))
        (ComplexShape.down ℕ) 0).obj
        ((topEquivalence p G).functor.obj (trivial p G))).HasHomology i)
    have h2 := quasiIso_of_isIso ((HomologicalComplex.singleMapHomologicalComplex
      (topEquivalence p G).functor (ComplexShape.down ℕ) 0).hom.app (trivial p G))
    exact quasiIso_comp (hφ' := h2) _ _

/-- `cd_p(↥⊤) ≤ cd_p(G)`: a resolution of `ℤ_p ∈ C_p(G)` restricts to one over `↥⊤`. -/
theorem cohomologicalDimension_top_le :
    cohomologicalDimension p (⊤ : Subgroup G) ≤ cohomologicalDimension p G :=
  le_iInf fun P => le_iInf fun n => le_iInf fun h =>
    cohomologicalDimension_le p _ (topResolution p G P) n fun m hm =>
      (topEquivalence p G).functor.map_isZero (h m hm)

/-- `vcd_p(G) ≤ cd_p(G)`: `G` is an open subgroup of itself. -/
theorem virtualCohomologicalDimension_le_cohomologicalDimension [IsTopologicalGroup G] :
    virtualCohomologicalDimension p G ≤ cohomologicalDimension p G :=
  (iInf_le _ ⊤).trans (cohomologicalDimension_top_le p G)

/-- Lower bound: if `vcd_p(G) = 0` then `ℤ_p` is projective in `C_p(H)` for some open subgroup
`H ≤ G`. The infimum over open subgroups is attained, and `cd_p(H) = 0` gives projectivity. -/
theorem exists_projective_of_virtualCohomologicalDimension_eq_zero [IsTopologicalGroup G]
    (h : virtualCohomologicalDimension p G = 0) :
    ∃ H : OpenSubgroup G, Projective (trivial p (H : Subgroup G)) := by
  obtain ⟨H, hH⟩ := iInf_lt_iff.1 (h.trans_lt zero_lt_one)
  exact ⟨H, projective_of_cohomologicalDimension_eq_zero p _ (Order.lt_one_iff.1 hH)⟩

/-- The action of `ℤ_[p]ˣ` on `ℤ_[p]` by multiplication, as a continuous representation.
Catalogue: ht-def-the-category-cp-g-of-profinite-zp-g-modules. -/
noncomputable def unitsMulRep_prepWitness : ContRepresentation ℤ_[p] ℤ_[p]ˣ ℤ_[p] :=
  .ofMonoidHom
    { toFun := fun u => (u : ℤ_[p]) • ContinuousLinearMap.id ℤ_[p] ℤ_[p]
      map_one' := by ext; simp
      map_mul' := fun u v => by ext; simp }

/-- The object `ℤ_[2]` of `TopRep ℤ_[2] ℤ_[2]ˣ` with the multiplication action of the units.
Catalogue: ht-def-the-category-cp-g-of-profinite-zp-g-modules. -/
noncomputable abbrev unitsMulTopRep_prepWitness : TopRep.{0} ℤ_[2] ℤ_[2]ˣ :=
  TopRep.of (unitsMulRep_prepWitness 2)

/-- Witness: `ℤ_2` with the multiplication action of the profinite group `ℤ_2ˣ` is a profinite
module, an object of `C_2(ℤ_2ˣ)` that is infinite and on which the group acts non-trivially
(`-1` acts by `-1`, see `unitsMulTopRep_action_ne_trivial_prepWitness`).
Catalogue: ht-def-the-category-cp-g-of-profinite-zp-g-modules. -/
theorem unitsMulTopRep_isProfinite_prepWitness : unitsMulTopRep_prepWitness.IsProfinite where
  compactSpace := inferInstanceAs (CompactSpace ℤ_[2])
  t2Space := inferInstanceAs (T2Space ℤ_[2])
  totallyDisconnectedSpace := inferInstanceAs (TotallyDisconnectedSpace ℤ_[2])
  continuous_action := by
    change Continuous fun q : ℤ_[2]ˣ × ℤ_[2] => (q.1 : ℤ_[2]) * q.2
    exact (Units.continuous_val.comp continuous_fst).mul continuous_snd

/-- The action in `unitsMulTopRep_prepWitness` is non-trivial: `-1 ∈ ℤ_[2]ˣ` sends `1` to
`-1 ≠ 1`.
Catalogue: ht-def-the-category-cp-g-of-profinite-zp-g-modules. -/
theorem unitsMulTopRep_action_ne_trivial_prepWitness :
    unitsMulTopRep_prepWitness.ρ (-1) (1 : ℤ_[2]) ≠ 1 := by
  change ((-1 : ℤ_[2]ˣ) : ℤ_[2]) * 1 ≠ 1
  intro h
  have h2 : ((2 : ℕ) : ℤ_[2]) = 0 := by
    have : (-1 : ℤ_[2]) = 1 := by simpa using h
    push_cast
    linear_combination -this
  exact absurd h2 (by
    intro h0
    have := congrArg (‖·‖) h0
    simp at this)

end ProfiniteRep.Sanity
