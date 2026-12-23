import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.ValueSequences
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Constructible
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.RationalComplex
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.LocalisedSheaves

/-!
# Tests of the lattices of constructible complexes on the charts of a quotient stack

* A complex of sheaves on the charts is such a lattice, if and only if its complex of projective
  systems on the lisse-étale site is a lattice of a constructible complex. So every lattice gives a
  constructible complex of `ℓ`-adic sheaves.
* The lattices are not the constructible complexes themselves. The kernel of `ℓ` on the constant
  `ℓ`-adic sheaf is a lattice and is not zero, but the constructible complex that it gives is zero.
-/

namespace WebsterWilliamson.Charts.ConstructibleSheafSanity

open CategoryTheory Limits DerivedCategory Opposite StatementNotions.WebsterWilliamson QuotientStack

noncomputable section

section Systems

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  {K : Plus (WeilSheaf S F (IntegerRing E))}

/-- The complexes of sheaves on the charts are lattices of constructible complexes, if their
complexes of projective systems are. -/
theorem constructibleComplex_iff : constructibleComplex S F (IntegerRing E) ℓ K ↔
    Weil.latticeComplex S F E ((toSystem S F (IntegerRing E)).mapDerivedPlus.obj K) :=
  iff_of_eq congr($((Weil.inverseImage_latticeComplex S F E).symm) K)

/-- A lattice gives a constructible complex of `ℓ`-adic sheaves. -/
theorem constructibleComplex_of [NeZero (ℓ : k)]
    (hK : constructibleComplex S F (IntegerRing E) ℓ K) : Weil.constructibleComplex S F E
      ((AdicComplex.of S F _).obj ((toSystem S F (IntegerRing E)).mapDerivedPlus.obj K)) :=
  Weil.constructibleComplex_of ⟨_, constructibleComplex_iff.1 hK⟩

end Systems

section Values

variable (ℓ : ℕ) (R : Type) [CommRing R]

/-- The projective system of the quotients by `ℓ ^ (m - 1)`. -/
def previousQuotients : ℕᵒᵖ ⥤ ModuleCat.{0} R :=
  (Monotone.functor (f := fun m : ℕ ↦ m - 1) fun _ _ h ↦ Nat.sub_le_sub_right h 1).op ⋙
    adicQuotients ℓ R

/-- The projective system of the quotients by `ℓ`, with the zero module as its first member. -/
def firstQuotients : ℕᵒᵖ ⥤ ModuleCat.{0} R :=
  (Monotone.functor (f := fun m : ℕ ↦ min m 1) fun _ _ h ↦ min_le_min_right 1 h).op ⋙
    adicQuotients ℓ R

variable {R} in
/-- Maps of modules that agree on the classes of a quotient are equal. -/
theorem hom_ext_quotient {I : Ideal R} {M : ModuleCat.{0} R} {f g : ModuleCat.of R (R ⧸ I) ⟶ M}
    (h : ∀ a : R, f (Ideal.Quotient.mk I a) = g (Ideal.Quotient.mk I a)) : f = g :=
  ModuleCat.hom_ext (LinearMap.ext fun x ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact h a)

/-- The projections to the quotients by `ℓ ^ (m - 1)`. -/
def toPrevious : adicQuotients ℓ R ⟶ previousQuotients ℓ R where
  app m := (adicQuotients ℓ R).map (homOfLE (m.unop.sub_le 1)).op
  naturality m _ _ := hom_ext_quotient (I := Ideal.span {(ℓ : R)} ^ m.unop) fun _ ↦ rfl

/-- The projections to the quotients by `ℓ`. -/
def toFirst : adicQuotients ℓ R ⟶ firstQuotients ℓ R where
  app m := (adicQuotients ℓ R).map (homOfLE (min_le_left m.unop 1)).op
  naturality m _ _ := hom_ext_quotient (I := Ideal.span {(ℓ : R)} ^ m.unop) fun _ ↦ rfl

variable {ℓ R} in
theorem mul_mem_span_pow {m : ℕ} {a : R} (ha : a ∈ Ideal.span {(ℓ : R)} ^ (m - 1)) :
    ℓ * a ∈ Ideal.span {(ℓ : R)} ^ m := by
  cases m with
  | zero => simp
  | succ n => exact pow_succ' (Ideal.span {(ℓ : R)}) n ▸
      Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) ha

/-- The products with `ℓ`. -/
def ofPrevious : previousQuotients ℓ R ⟶ adicQuotients ℓ R where
  app m := ModuleCat.ofHom (Submodule.mapQ (Ideal.span {(ℓ : R)} ^ (m.unop - 1))
    (Ideal.span {(ℓ : R)} ^ m.unop) (LinearMap.mulLeft R (ℓ : R)) fun _ ↦ mul_mem_span_pow)
  naturality m n f := hom_ext_quotient (I := Ideal.span {(ℓ : R)} ^ (m.unop - 1)) fun a ↦ by
    rfl

theorem toPrevious_comp : toPrevious ℓ R ≫ ofPrevious ℓ R = ℓ • 𝟙 _ :=
  NatTrans.ext (funext fun m ↦ hom_ext_quotient (I := Ideal.span {(ℓ : R)} ^ m.unop) fun a ↦ by
    rw [NatTrans.app_nsmul]
    exact (congrArg (Ideal.Quotient.mk _) (nsmul_eq_mul ℓ a).symm).trans
      (map_nsmul (Ideal.Quotient.mk (Ideal.span {(ℓ : R)} ^ m.unop)) ℓ a))

variable {ℓ R}

theorem mem_of_mul_mem [IsDomain R] (hℓ : (ℓ : R) ≠ 0) {m : ℕ} {a : R}
    (ha : ℓ * a ∈ Ideal.span {(ℓ : R)} ^ m) : a ∈ Ideal.span {(ℓ : R)} ^ (m - 1) := by
  cases m with
  | zero => simp
  | succ n =>
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha ⊢
    exact (mul_dvd_mul_iff_left hℓ).1 (pow_succ' (ℓ : R) n ▸ ha)

theorem injective_ofPrevious [IsDomain R] (hℓ : (ℓ : R) ≠ 0) (m : ℕᵒᵖ) :
    Function.Injective ((ofPrevious ℓ R).app m) :=
  (injective_iff_map_eq_zero _).2 fun x hx ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(ℓ : R)} ^ (m.unop - 1)) x
    exact Ideal.Quotient.eq_zero_iff_mem.2 (mem_of_mul_mem hℓ (Ideal.Quotient.eq_zero_iff_mem.1 hx))

/-- The modules `R / ℓ` are the cokernels of `ℓ`. -/
theorem exact_toFirst (m : ℕᵒᵖ) :
    Function.Exact ((ofPrevious ℓ R).app m) ((toFirst ℓ R).app m) := fun x ↦ by
  refine ((surjective_quotients ℓ (min_le_left m.unop 1)).2 x).trans ?_
  obtain ⟨m⟩ := m
  cases m with
  | zero =>
    have : Subsingleton (R ⧸ Ideal.span {(ℓ : R)} ^ 0) :=
      Ideal.Quotient.subsingleton_iff.2 ((pow_zero _).trans Ideal.one_eq_top)
    exact ⟨fun _ ↦ ⟨0, this.elim _ _⟩, fun _ ↦ ⟨x, this.elim _ _⟩⟩
  | succ n =>
    have h (a : R) : ℓ * a = (ℓ : R) ^ min (n + 1) 1 * a := by simp
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(ℓ : R)} ^ (n + 1)) y
      exact ⟨Ideal.Quotient.mk (Ideal.span {(ℓ : R)} ^ n) a,
        (congrArg (Ideal.Quotient.mk _) (h a)).trans hy⟩
    · rintro ⟨y, hy⟩
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(ℓ : R)} ^ n) y
      exact ⟨Ideal.Quotient.mk (Ideal.span {(ℓ : R)} ^ (n + 1)) a,
        (congrArg (Ideal.Quotient.mk _) (h a).symm).trans hy⟩

theorem smul_eq_zero_of_first {n : ℕ} (y : R ⧸ Ideal.span {(ℓ : R)} ^ min n 1) {m : ℕ}
    (hm : m ≠ 0) : (ℓ : R) ^ m • y = 0 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _
    (Ideal.pow_le_pow_right ((min_le_right n 1).trans (Nat.one_le_iff_ne_zero.2 hm))
      (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) m)))

theorem surjective_firstQuotients {m n : ℕ} (h : m ≤ n) :
    Function.Surjective ((firstQuotients ℓ R).map (homOfLE h).op) ∧
      ∀ x, (firstQuotients ℓ R).map (homOfLE h).op x = 0 ↔ ∃ y, (ℓ : R) ^ m • y = x := by
  have key := surjective_quotients (R := R) ℓ (min_le_min_right 1 h)
  refine ⟨key.1, fun x ↦ (key.2 x).trans ?_⟩
  obtain rfl | hm := eq_or_ne m 0
  · rfl
  · exact ⟨fun ⟨y, hy⟩ ↦ ⟨0, (smul_zero _).trans
      ((smul_eq_zero_of_first y (by simp [hm])).symm.trans hy)⟩, fun ⟨y, hy⟩ ↦
        ⟨0, (smul_zero _).trans ((smul_eq_zero_of_first y hm).symm.trans hy)⟩⟩

end Values

section Kernel

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] (Z : Set (SemiInvariant S))
  (b : ℤ)

omit [NeZero (ℓ : k)] in
theorem epi_toPrevious (u : ℤ_[ℓ]ˣ) :
    Epi (locallyConstantMap F (scalarAut_hom_comp u (toPrevious ℓ ℤ_[ℓ])) Z) := by
  have h (m : ℕ) : Function.Surjective ((toPrevious ℓ ℤ_[ℓ]).app (op m)) :=
    (surjective_quotients ℓ (m.sub_le 1)).1
  let T : ShortComplex (WeilSheaf S F ℤ_[ℓ]) :=
    .mk (locallyConstantMap F (scalarAut_hom_comp u (toPrevious ℓ ℤ_[ℓ])) Z)
      (0 : _ ⟶ locallyConstantSheaf F (previousQuotients ℓ ℤ_[ℓ]) (scalarAut _ u) Z) comp_zero
  refine (ShortComplex.exact_iff_epi T rfl).1 (exact_of_exists_isEtale _ fun p
    (x : LocallyConstant (p.locus Z) ((previousQuotients ℓ ℤ_[ℓ]).obj (.op p.level))) _ P ↦
      ⟨p, 𝟙 p, .id, ⟨P, rfl⟩, x.map (Function.surjInv (h _)), ?_⟩)
  exact Eq.trans (LocallyConstant.ext fun P ↦ Function.surjInv_eq (h _) _)
    (congr($((locallyConstantSheaf F _ _ Z).obj.map_id (.op p)) x)).symm

/-- The kernel of `ℓ` on the constant `ℓ`-adic sheaf is a lattice of a constructible complex. -/
theorem constructibleComplex_kernel : constructibleComplex S F ℤ_[ℓ] ℓ
    ((Plus.singleFunctor _ 0).obj (kernel (ℓ • 𝟙 (constantSheaf F ℓ Z b)))) := by
  let u := (isUnit_natCard k ℓ).unit ^ (-b)
  let p := locallyConstantMap F (scalarAut_hom_comp u (toPrevious ℓ ℤ_[ℓ])) Z
  let i := locallyConstantMap F (scalarAut_hom_comp u (ofPrevious ℓ ℤ_[ℓ])) Z
  have hℓ : (ℓ : ℤ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero
  obtain ⟨w, hw⟩ := shortExact_locallyConstantMap (F := F) (scalarAut_hom_comp u _)
    (scalarAut_hom_comp u _) (injective_ofPrevious hℓ) exact_toFirst
      (fun m ↦ (surjective_quotients ℓ (min_le_left m.unop 1)).1) Z
  have : Epi p := epi_toPrevious Z u
  have : Mono i := hw.mono_f
  have hpi : p ≫ i = ℓ • 𝟙 (constantSheaf F ℓ Z b) := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun q ↦ ModuleCat.hom_ext (LinearMap.ext
      fun (x : LocallyConstant (q.unop.locus Z) ((adicQuotients ℓ ℤ_[ℓ]).obj (op q.unop.level))) ↦
        LocallyConstant.ext fun P ↦ ?_)))
    let e : End (constantSheaf F ℓ Z b) →+ (adicQuotients ℓ ℤ_[ℓ]).obj (op q.unop.level) :=
      .mk' (fun g ↦ (show LocallyConstant (q.unop.locus Z) ((adicQuotients ℓ ℤ_[ℓ]).obj
        (op q.unop.level)) from g.hom.app q x) P) fun _ _ ↦ rfl
    let e' : End (adicQuotients ℓ ℤ_[ℓ]) →+ (adicQuotients ℓ ℤ_[ℓ]).obj (op q.unop.level) :=
      .mk' (fun f ↦ f.app _ (x P)) fun _ _ ↦ rfl
    exact (congrArg e' (toPrevious_comp ℓ ℤ_[ℓ])).trans
      ((map_nsmul e' ℓ (𝟙 _)).trans (map_nsmul e ℓ (𝟙 _)).symm)
  have (n : ℕ) : Finite ((firstQuotients ℓ ℤ_[ℓ]).obj (op n)) :=
    finite_quotient_span_pow ℓ ℤ_[ℓ] (min n 1)
  let P := constructibleComplex S F ℤ_[ℓ] ℓ
  have h₂ : P ((Plus.singleFunctor _ 0).obj (constantSheaf F ℓ Z b)) :=
    (isConstructible_quotients ℓ _ Z).constructibleComplex
  have h₃ := (isConstructible_locallyConstantSheaf (F := F) (scalarAut _ u) Z
    (surjective_firstQuotients (ℓ := ℓ) (R := ℤ_[ℓ]))).constructibleComplex
  obtain ⟨_, hT⟩ := exists_singleFunctor_distinguished hw
  have h₁ := P.ext_of_isTriangulatedClosed₁ _ hT h₂ h₃
  have hp : (ShortComplex.mk (kernel.ι p) p (kernel.condition p)).ShortExact :=
    { exact := ShortComplex.exact_kernel p }
  obtain ⟨_, hT'⟩ := exists_singleFunctor_distinguished hp
  exact P.prop_of_iso ((Plus.singleFunctor _ 0).mapIso
    ((kernelCompMono p i).symm ≪≫ kernelIsoOfEq hpi)) (P.ext_of_isTriangulatedClosed₁ _ hT' h₂ h₁)

/-- The product with `ℓ` of a section of the constant `ℓ`-adic sheaf. -/
theorem smul_app {q : Chart S F}
    (s : LocallyConstant (q.locus Z) ((adicQuotients ℓ ℤ_[ℓ]).obj (op q.level))) :
    (ℓ • 𝟙 (constantSheaf F ℓ Z b)).hom.app (op q) s = ℓ • s :=
  map_nsmul (AddMonoidHom.mk' (fun g : End (constantSheaf F ℓ Z b) ↦
    (show LocallyConstant (q.locus Z) ((adicQuotients ℓ ℤ_[ℓ]).obj (op q.level)) from
      g.hom.app (op q) s)) fun _ _ ↦ rfl) ℓ (𝟙 _)

/-- A monomorphism of sheaves is injective on sections. -/
theorem injective_app {R : Type} [CommRing R] {V W : WeilSheaf S F R} (f : V ⟶ W) [Mono f]
    (q : (Chart S F)ᵒᵖ) : Function.Injective (f.hom.app q) :=
  have : Mono ((sheafToPresheaf _ _).map f) := inferInstance
  (ModuleCat.mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 this q)

/-- If the closed substack has a point, then the kernel of `ℓ` is not zero. -/
theorem not_isZero_kernel {q : Chart S F} (hq : q.level ≠ 0) (hZ : (q.locus Z).Nonempty) :
    ¬ IsZero (kernel (ℓ • 𝟙 (constantSheaf F ℓ Z b))) := fun h ↦ by
  have : Mono (ℓ • 𝟙 (constantSheaf F ℓ Z b)) := Preadditive.mono_of_isZero_kernel _ h
  obtain ⟨P, hP⟩ := hZ
  let I := Ideal.span {(ℓ : ℤ_[ℓ])}
  let s : LocallyConstant (q.locus Z) (ℤ_[ℓ] ⧸ I ^ q.level) :=
    .const _ (Ideal.Quotient.mk _ ((ℓ : ℤ_[ℓ]) ^ (q.level - 1)))
  have hs : ℓ • s = 0 := LocallyConstant.ext fun _ ↦ by
    refine (map_nsmul (Ideal.Quotient.mk (I ^ q.level)) ℓ _).symm.trans
      (Ideal.Quotient.eq_zero_iff_mem.2 ?_)
    rw [nsmul_eq_mul, mul_pow_sub_one hq]
    exact Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _
  have h₀ : s = 0 := injective_app (ℓ • 𝟙 (constantSheaf F ℓ Z b)) (op q)
    ((smul_app Z b s).trans (hs.trans (map_zero _).symm))
  have h₁ : (ℓ : ℤ_[ℓ]) ^ (q.level - 1) ∈ I ^ q.level :=
    Ideal.Quotient.eq_zero_iff_mem.1 (DFunLike.congr_fun h₀ ⟨P, hP⟩)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    pow_dvd_pow_iff PadicInt.prime_p.ne_zero PadicInt.prime_p.not_isUnit] at h₁
  omega

/-- As a complex of `ℓ`-adic sheaves, the kernel of `ℓ` on the constant `ℓ`-adic sheaf is zero. -/
theorem isZero_kernel : IsZero ((AdicComplex.of S F ℤ_[ℓ]).obj
    ((toSystem S F ℤ_[ℓ]).mapDerivedPlus.obj
      ((Plus.singleFunctor _ 0).obj (kernel (ℓ • 𝟙 (constantSheaf F ℓ Z b)))))) := by
  refine (isZero_obj_iff (P := cohomologyProperty (nullSystem S F ℤ_[ℓ]))
    (AdicComplex.of S F ℤ_[ℓ])).2 (ObjectProperty.prop_of_iso _ ((singlePlusIso _).app _).symm
      (cohomologyProperty_singleFunctor ⟨1, fun m ↦ ?_⟩))
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun q ↦ ModuleCat.hom_ext (LinearMap.ext
    fun (s : (kernel (ℓ • 𝟙 (constantSheaf F ℓ Z b))).obj.obj (op (q.unop.toChart (m + 1)))) ↦ ?_)))
  let ι := kernel.ι (ℓ • 𝟙 (constantSheaf F ℓ Z b))
  let f : q.unop.toChart m ⟶ q.unop.toChart (m + 1) := LisseEtale.chartMap (𝟙 q.unop) m.le_succ
  let t : LocallyConstant ((q.unop.toChart (m + 1)).locus Z)
      (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])} ^ (m + 1)) :=
    ι.hom.app (op (q.unop.toChart (m + 1))) s
  have ht : ℓ • t = 0 := (smul_app Z b t).symm.trans
    congr(($(kernel.condition (ℓ • 𝟙 (constantSheaf F ℓ Z b)))).hom.app _ s)
  refine injective_app ι (op (q.unop.toChart m)) (Eq.trans
    (NatTrans.naturality_apply ι.hom f.op s) (Eq.trans ?_ (map_zero _).symm))
  refine LocallyConstant.ext fun P ↦ ?_
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (t (Chart.locusMap Z f P))
  have h₁ : ℓ * a ∈ Ideal.span {(ℓ : ℤ_[ℓ])} ^ (m + 1) := by
    rw [← nsmul_eq_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.1 ((map_nsmul _ ℓ a).trans
      ((congrArg (ℓ • ·) ha).trans (DFunLike.congr_fun ht (Chart.locusMap Z f P))))
  have h₂ : (adicQuotients ℓ ℤ_[ℓ]).map (homOfLE m.le_succ).op (t (Chart.locusMap Z f P)) = 0 :=
    (congrArg _ ha.symm).trans (Ideal.Quotient.eq_zero_iff_mem.2
      (mem_of_mul_mem PadicInt.prime_p.ne_zero h₁))
  let θ : Aut (adicQuotients ℓ ℤ_[ℓ]) := scalarAut _ ((isUnit_natCard k ℓ).unit ^ (-b))
  exact (congrArg ((θ ^ f.power).hom.app _) h₂).trans (map_zero _)

end Kernel

end

end WebsterWilliamson.Charts.ConstructibleSheafSanity
