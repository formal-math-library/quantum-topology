import Canon.Topology.Stratified.MuStratification
import Canon.Topology.Stratified.MuStratification.Sanity
import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Sites.LocalSite

universe u

open CategoryTheory Limits TopologicalSpace Topology Opposite

noncomputable section

namespace RT.Witnesses.Topology.Stratified.MuStratification

variable {P : TopCat.{u}}

/-- The opens of a nonempty subsingleton space form a local site (the only covering sieve
of the whole space is the maximal one). -/
theorem isLocalSite_of_subsingleton [Subsingleton P] [Nonempty P] :
    (Opens.grothendieckTopology P).IsLocalSite where
  eq_top_of_mem S hS := by
    obtain ⟨x⟩ := ‹Nonempty P›
    have hx : x ∈ (⊤_ Opens P) := (terminal.from (⊤ : Opens P)).le trivial
    obtain ⟨V, f, hf, hxV⟩ := hS x hx
    have hV : V = ⊤ := eq_top_iff.2 fun y _ => Subsingleton.elim x y ▸ hxV
    ext W g
    simp only [Sieve.top_apply, iff_true]
    have hg : g = homOfLE (hV ▸ le_top) ≫ f := Subsingleton.elim _ _
    rw [hg]
    exact S.downward_closed hf _

/-- Every sheaf of sets on a nonempty subsingleton space is constant. -/
theorem isConstant_of_subsingleton [Subsingleton P] [Nonempty P] (F : P.Sheaf (Type u)) :
    F.IsConstant (Opens.grothendieckTopology P) := by
  have := isLocalSite_of_subsingleton (P := P)
  rw [Sheaf.isConstant_iff_isIso_counit_app _ F (isTerminalTop (α := Opens P))]
  set adj := constantSheafAdj (Opens.grothendieckTopology P) (Type u)
    (isTerminalTop (α := Opens P))
  have htop : IsIso (((sheafSections _ _).obj (op ⊤)).map (adj.counit.app F)) := by
    have : IsIso (adj.unit.app (((sheafSections _ _).obj (op ⊤)).obj F) ≫
        ((sheafSections _ _).obj (op ⊤)).map (adj.counit.app F)) := by
      rw [adj.right_triangle_components F]
      exact IsIso.id _
    exact IsIso.of_isIso_comp_left (adj.unit.app _) _
  have hV : ∀ V : Opens P, V = ⊥ ∨ V = ⊤ := fun V => by
    by_cases h : ∃ x, x ∈ V
    · obtain ⟨x, hx⟩ := h
      exact Or.inr (eq_top_iff.2 fun y _ => Subsingleton.elim x y ▸ hx)
    · exact Or.inl (eq_bot_iff.2 fun y hy => (h ⟨y, hy⟩).elim)
  have happ : ∀ U, IsIso ((adj.counit.app F).hom.app U) := by
    rintro ⟨V⟩
    rcases hV V with rfl | rfl
    · exact isIso_of_isTerminal (TopCat.Sheaf.isTerminalOfEmpty _)
        (TopCat.Sheaf.isTerminalOfEmpty _) _
    · exact htop
  have : IsIso ((sheafToPresheaf _ _).map (adj.counit.app F)) :=
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ happ
  exact (fullyFaithfulSheafToPresheaf _ _).isIso_of_isIso_map _

/-- Every sheaf of sets on a subsingleton space is locally constant (take `U = ⊤`). -/
theorem isLocallyConstant_of_subsingleton [Subsingleton P] (F : P.Sheaf (Type u)) :
    F.IsLocallyConstant := fun x => by
  have : Nonempty (⊤ : Opens P) := ⟨⟨x, trivial⟩⟩
  exact ⟨⊤, trivial, isConstant_of_subsingleton (P := TopCat.of (⊤ : Opens P)) _⟩

/-- Every sheaf of vector spaces on a subsingleton space is constant (taking global
sections is fully faithful). -/
theorem isConstant_module_of_subsingleton {k : Type u} [Field k] [Subsingleton P]
    (F : CategoryTheory.Sheaf (Opens.grothendieckTopology P) (ModuleCat.{u} k)) :
    F.IsConstant (Opens.grothendieckTopology P) := by
  have hV : ∀ V : Opens P, V = ⊥ ∨ V = ⊤ := fun V => by
    by_cases h : ∃ x, x ∈ V
    · obtain ⟨x, hx⟩ := h
      exact Or.inr (eq_top_iff.2 fun y _ => Subsingleton.elim x y ▸ hx)
    · exact Or.inl (eq_bot_iff.2 fun y hy => (h ⟨y, hy⟩).elim)
  have key : ∀ (G H : CategoryTheory.Sheaf (Opens.grothendieckTopology P) (ModuleCat.{u} k))
      (f : G.obj.obj (op ⊤) ⟶ H.obj.obj (op ⊤)), ∃ φ : G ⟶ H, φ.hom.app (op ⊤) = f := by
    intro G H f
    have hex : ∀ V : Opens P, ∃ g : G.obj.obj (op V) ⟶ H.obj.obj (op V), V = ⊤ → HEq g f := by
      intro V
      by_cases h : V = ⊤
      · subst h
        exact ⟨f, fun _ => HEq.rfl⟩
      · obtain rfl := (hV V).resolve_right h
        exact ⟨(TopCat.Sheaf.isTerminalOfEmpty H).from _, fun h' => (h h').elim⟩
    choose g hg using hex
    let φ : G.obj ⟶ H.obj :=
      { app := fun V => g V.unop
        naturality := by
          rintro ⟨V⟩ ⟨W⟩ i
          rcases hV W with rfl | rfl
          · exact (TopCat.Sheaf.isTerminalOfEmpty H).hom_ext _ _
          · obtain rfl : V = ⊤ := top_le_iff.1 i.unop.le
            have hi : i = 𝟙 _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
            rw [hi, G.obj.map_id, H.obj.map_id]
            exact (Category.id_comp _).trans (Category.comp_id _).symm }
    exact ⟨(fullyFaithfulSheafToPresheaf _ _).preimage φ, eq_of_heq (hg ⊤ rfl)⟩
  have hfull : ((sheafSections (Opens.grothendieckTopology P) (ModuleCat.{u} k)).obj
      (op ⊤)).Full := ⟨fun {G H} f => key G H f⟩
  have hfaithful : ((sheafSections (Opens.grothendieckTopology P) (ModuleCat.{u} k)).obj
      (op ⊤)).Faithful := by
    refine ⟨fun {G H} a b h => (fullyFaithfulSheafToPresheaf _ _).map_injective
      (NatTrans.ext (funext ?_))⟩
    rintro ⟨V⟩
    rcases hV V with rfl | rfl
    · exact (TopCat.Sheaf.isTerminalOfEmpty H).hom_ext _ _
    · exact h
  let adj := constantSheafAdj (Opens.grothendieckTopology P) (ModuleCat.{u} k)
    (isTerminalTop (α := Opens P))
  have : IsIso adj.counit := inferInstance
  exact Sheaf.isConstant_of_iso _ (asIso (adj.counit.app F)).symm

/-- Every sheaf of vector spaces on a subsingleton space is locally constant. -/
theorem isLocallyConstant_module_of_subsingleton {k : Type u} [Field k] [Subsingleton P]
    (F : P.Sheaf (ModuleCat.{u} k)) : F.IsLocallyConstant := fun _ =>
  ⟨⊤, trivial, isConstant_module_of_subsingleton (P := TopCat.of (⊤ : Opens P)) _⟩

/-- Local constancy is invariant under isomorphism. -/
theorem isLocallyConstant_module_of_iso {k : Type u} [Field k]
    {F G : P.Sheaf (ModuleCat.{u} k)} (e : F ≅ G) (hF : F.IsLocallyConstant) :
    G.IsLocallyConstant := fun x => by
  obtain ⟨U, hx, hU⟩ := hF x
  exact ⟨U, hx, Sheaf.isConstant_congr _ (U.sheafRestrict.mapIso e)⟩

/-- A sheaf of vector spaces without nonzero sections is constant. -/
theorem isConstant_of_isZero {k : Type u} [Field k]
    (F : CategoryTheory.Sheaf (Opens.grothendieckTopology P) (ModuleCat.{u} k))
    (hF : ∀ V, IsZero (F.obj.obj V)) : F.IsConstant (Opens.grothendieckTopology P) := by
  have h₁ : IsZero F := (IsZero.iff_id_eq_zero _).2
    ((fullyFaithfulSheafToPresheaf _ _).map_injective
      (NatTrans.ext (funext fun V => (hF V).eq_of_src _ _)))
  have h₂ : IsZero ((constantSheaf (Opens.grothendieckTopology P) (ModuleCat.{u} k)).obj
      (F.obj.obj (op ⊤))) := (IsZero.iff_id_eq_zero _).2
    (((constantSheafAdj (Opens.grothendieckTopology P) (ModuleCat.{u} k)
      (isTerminalTop (α := Opens P))).homEquiv _ _).injective ((hF (op ⊤)).eq_of_src _ _))
  exact Sheaf.isConstant_of_iso _ (h₁.iso h₂)

/-- A zero sheaf of vector spaces is locally constant. -/
theorem isLocallyConstant_of_isZero {k : Type u} [Field k] {F : P.Sheaf (ModuleCat.{u} k)}
    (hF : IsZero F) : F.IsLocallyConstant := fun _ => by
  have h := ((sheafToPresheaf (Opens.grothendieckTopology P) (ModuleCat.{u} k)).map_isZero hF).obj
  refine ⟨⊤, trivial, isConstant_of_isZero (P := TopCat.of (⊤ : Opens P)) _ ?_⟩
  exact fun V => h _

/-- If `L` is left adjoint to `R` and `L R ≅ 1`, then `L (Rⁿ R F)` is `F` or zero. -/
theorem iso_or_isZero_rightDerived {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
    [HasInjectiveResolutions A] {L : B ⥤ A} {R : A ⥤ B} [R.Additive] (adj : L ⊣ R)
    (e : R ⋙ L ≅ 𝟭 A) (F : A) (n : ℕ) :
    Nonempty (F ≅ L.obj ((R.rightDerived n).obj F)) ∨
      IsZero (L.obj ((R.rightDerived n).obj F)) := by
  have : L.IsLeftAdjoint := adj.isLeftAdjoint
  have : L.PreservesZeroMorphisms := inferInstance
  have : PreservesColimitsOfSize.{0, 0} L := adj.leftAdjoint_preservesColimits
  have : PreservesLimitsOfSize.{0, 0} R := adj.rightAdjoint_preservesLimits
  have key : ∀ S : ShortComplex A, Nonempty (L.obj (S.map R).homology ≅ S.homology) := by
    intro S
    have : PreservesLimit (parallelPair S.g 0) (R ⋙ L) := preservesLimit_of_natIso _ e.symm
    have h₁ := isLimitOfPreserves R (limit.isLimit (parallelPair S.g 0))
    have h₂ := isLimitOfPreserves (R ⋙ L) (limit.isLimit (parallelPair S.g 0))
    have : PreservesLimit (parallelPair S.g 0 ⋙ R) L :=
      preservesLimit_of_preserves_limit_cone h₁ h₂
    have i : parallelPair S.g 0 ⋙ R ≅ parallelPair (R.map S.g) 0 :=
      parallelPair.ext (Iso.refl _) (Iso.refl _)
        ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.comp_id _).trans ((R.map_zero _ _).trans (Category.id_comp _).symm))
    have hg : PreservesLimit (parallelPair (S.map R).g 0) L := preservesLimit_of_iso_diagram L i
    have : L.PreservesLeftHomologyOf (S.map R) := ⟨fun h => ⟨hg, inferInstance⟩⟩
    have i' : (S.map R).map L ≅ S :=
      ShortComplex.isoMk (e.app _) (e.app _) (e.app _) (e.hom.naturality S.f).symm
        (e.hom.naturality S.g).symm
    exact ⟨((S.map R).mapHomologyIso L).symm ≪≫ ShortComplex.homologyMapIso i'⟩
  obtain ⟨I⟩ : Nonempty (InjectiveResolution F) := HasInjectiveResolution.out
  have i : L.obj ((R.rightDerived n).obj F) ≅ I.cocomplex.homology n :=
    L.mapIso (I.isoRightDerivedObj R n) ≪≫ (key (I.cocomplex.sc n)).some
  cases n with
  | zero =>
    have := I.quasiIso
    exact Or.inl ⟨(HomologicalComplex.singleObjHomologySelfIso _ _ _).symm ≪≫
      asIso (HomologicalComplex.homologyMap I.ι 0) ≪≫ i.symm⟩
  | succ n => exact Or.inr ((I.cocomplex_exactAt_succ n).isZero_homology.of_iso i)

/-- `j^* Rⁿ j_* F` is locally constant for an open embedding `j` and a locally constant
sheaf `F` (it is `F` or zero). -/
theorem isLocallyConstant_rightDerived {k : Type u} [Field k] {Y Z : TopCat.{u}} (j : Y ⟶ Z)
    (hj : IsOpenEmbedding j) (F : Y.Sheaf (ModuleCat.{u} k)) (hF : F.IsLocallyConstant) (n : ℕ) :
    ((TopCat.Sheaf.pullback (ModuleCat.{u} k) j).obj
      (((TopCat.Sheaf.pushforward (ModuleCat.{u} k) j).rightDerived n).obj F)).IsLocallyConstant := by
  have hfun : hj.isOpenMap.functor ⋙ Opens.map j = 𝟭 (Opens Y) :=
    CategoryTheory.Functor.ext (fun V : Opens Y => TopologicalSpace.Opens.map_functor_eq' j hj V)
      (fun _ _ _ => Subsingleton.elim _ _)
  let α : (hj.isOpenMap.functor ⋙ Opens.map j).op ≅ (𝟭 (Opens Y)).op :=
    eqToIso (congrArg Functor.op hfun)
  let β : ∀ G : Y.Sheaf (ModuleCat.{u} k),
      (hj.isOpenMap.functor ⋙ Opens.map j).op ⋙ G.obj ≅ (𝟭 (Opens Y)).op ⋙ G.obj :=
    fun G => Functor.isoWhiskerRight α G.obj
  let e : TopCat.Sheaf.pushforward (ModuleCat.{u} k) j ⋙ TopCat.Sheaf.pullback (ModuleCat.{u} k) j ≅
      𝟭 (Y.Sheaf (ModuleCat.{u} k)) :=
    Functor.isoWhiskerLeft _ (hj.sheafPullbackIso (ModuleCat.{u} k)) ≪≫
      NatIso.ofComponents (fun G => (fullyFaithfulSheafToPresheaf _ _).preimageIso (β G))
        (fun φ => (fullyFaithfulSheafToPresheaf _ _).map_injective
          (NatTrans.ext (funext fun V => (NatTrans.naturality
            ((sheafToPresheaf (Opens.grothendieckTopology Y) (ModuleCat.{u} k)).map φ)
            (α.hom.app V)).symm)))
  rcases iso_or_isZero_rightDerived
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} k) j) e F n with ⟨⟨i⟩⟩ | h
  · exact isLocallyConstant_module_of_iso i hF
  · exact isLocallyConstant_of_isZero h

/-- The admissible strata of `𝔸¹(ℂ) = ℂ`: the sets `Z(ℂ)` of the locally closed (automatically
smooth) subvarieties `Z ⊆ 𝔸¹`, i.e. the finite and the cofinite subsets. -/
def IsStratumA1 (s : Set (TopCat.of ℂ)) : Prop := s.Finite ∨ sᶜ.Finite

open Classical in
/-- The closed conormal of a stratum `s` of `𝔸¹(ℂ)` in `T*𝔸¹(ℂ) = ℂ × ℂ` (pairs `(x, ξ)`): the
cotangent fibres over `s` for a finite `s` (points), the zero section over `closure s` for an
infinite (open dense) one. -/
def conormalA1 (s : Set (TopCat.of ℂ)) : Set (ℂ × ℂ) :=
  if s.Finite then {p | p.1 ∈ s} else {p | p.1 ∈ closure s ∧ p.2 = 0}

/-- The conical Lagrangian `N = T*_{𝔸¹} 𝔸¹ ∪ T*_0 𝔸¹`: the zero section and the fibre over `0`. -/
def nA1 : Set (ℂ × ℂ) := {p | p.2 = 0} ∪ {p | p.1 = 0}

/-- The strata `{0}` (`true`) and `ℂ ∖ {0}` (`false`) of `𝔸¹(ℂ)`. -/
def stratumA1 (b : Bool) : Set (TopCat.of ℂ) := cond b {0} {0}ᶜ

/-- The µ-stratification of `𝔸¹(ℂ) = ℂ` into the point `{0}` and its complement `ℂ ∖ {0}`,
adapted to the conical Lagrangian `N = T*_{𝔸¹} 𝔸¹ ∪ T*_0 𝔸¹ ⊆ ℂ × ℂ`: the standard
two-stratum example for the pair `(𝔸¹, 0)` of Kashiwara–Schapira §8. The µ-condition along
`ℂ ∖ {0}` holds as `j^* Rⁿ j_* F` is `F` or zero (open embedding); along the point stratum every
sheaf is constant. -/
def muA1 (k : Type) [Field k] :
    TopCat.MuStratification k (TopCat.of ℂ) IsStratumA1 conormalA1 nA1 where
  ι := Bool
  finite := inferInstance
  stratum := stratumA1
  nonempty
    | true => Set.singleton_nonempty _
    | false => ⟨(1 : ℂ), by simp [stratumA1]⟩
  isLocallyClosed
    | true => isClosed_singleton.isLocallyClosed
    | false => isOpen_compl_singleton.isLocallyClosed
  isStratum
    | true => Or.inl (Set.finite_singleton _)
    | false => Or.inr (by simp [stratumA1])
  pairwiseDisjoint := by
    rintro (_ | _) (_ | _) h
    · exact (h rfl).elim
    · exact disjoint_compl_left
    · exact disjoint_compl_right
    · exact (h rfl).elim
  iUnion_eq := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hx : x = 0
    · exact ⟨true, hx⟩
    · exact ⟨false, hx⟩
  frontier := by
    rintro (_ | _) (_ | _) h
    · exact subset_closure
    · simp [stratumA1]
    · obtain ⟨x, hx, hx'⟩ := h
      simp only [stratumA1, cond_true, cond_false, closure_singleton] at hx hx'
      exact (hx' hx).elim
    · exact subset_closure
  subset_conormal := by
    rintro ⟨x, ξ⟩ hp
    simp only [Set.mem_iUnion]
    rcases hp with hp | hp
    · refine ⟨false, ?_⟩
      have hinf : ¬ (stratumA1 false).Finite := (Set.finite_singleton (0 : ℂ)).infinite_compl
      rw [conormalA1, if_neg hinf]
      exact ⟨by simp [stratumA1], hp⟩
    · refine ⟨true, ?_⟩
      rw [conormalA1, if_pos (show (stratumA1 true).Finite from Set.finite_singleton _)]
      exact hp
  isLocallyConstant := by
    rintro i₁ (_ | _) h F hF n
    · cases i₁ with
      | false =>
        exact isLocallyConstant_rightDerived _
          (show IsOpen (stratumA1 false) from
            isOpen_compl_singleton).isOpenEmbedding_subtypeVal F hF n
      | true =>
        have h1 := h (show (1 : ℂ) ∈ stratumA1 false by simp [stratumA1])
        simp [stratumA1] at h1
    · have : Subsingleton (stratumA1 true) := Set.subsingleton_singleton.coe_sort
      exact isLocallyConstant_module_of_subsingleton _

end RT.Witnesses.Topology.Stratified.MuStratification
