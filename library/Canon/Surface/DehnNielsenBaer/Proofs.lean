/-
Proofs of the theorem of Dehn, Nielsen and Baer.
-/
import Canon.Bridge.Proofs.Surface.DehnNielsenBaer.Inducing
import Canon.Bridge.Proofs.Surface.DehnNielsenBaer.Orientation
import Canon.Lemmas.Surface.ExtendedMappingClass
import Canon.Lemmas.Surface.GroupSecondHomologyFixing
import Canon.Lemmas.Surface.StandardGroup
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Lemmas.Manifold.Orientation.HomeomorphPullback
import Canon.Surface.DehnNielsenBaer.Statements

/-!
# The theorem of Dehn, Nielsen and Baer: proofs

The homomorphism from extended mapping classes to outer classes of the fundamental group is
injective and surjective for a closed orientable surface of positive genus, and the classes of
orientation-preserving homeomorphisms go onto the outer classes fixing the second homology.
-/

open scoped Manifold ContDiff
open CategoryTheory Homeomorph FundamentalGroup

noncomputable section

namespace Surface

variable {S : Type*} [TopologicalSpace S] [PathConnectedSpace S]

/-- For every homeomorphism and path, the value of the homomorphism is the class of the automorphism
given by the formula. -/
private theorem exists_mulAut_formula (x : S) (f : S ≃ₜ S) (γ : Path x (f x)) :
    ∃ φ : MulAut (FundamentalGroup.Concat S x),
      (∀ a : Path x x, φ (FundamentalGroup.Concat.mk a) =
        FundamentalGroup.Concat.mk (γ.trans ((a.map f.continuous).trans γ.symm))) ∧
      MappingClassGroup.toOuterMulAut x (MappingClassGroup.mk f) = QuotientGroup.mk φ := by
  refine ⟨f.mulAutFundamentalGroup γ.symm, fun a => ?_, toOuterMulAut_eq_mk x f γ.symm⟩
  rw [f.mulAutFundamentalGroup_concatMk, Path.symm_symm]

private theorem injective_toOuterMulAut {g : ℕ} (hg : 1 ≤ g) (hS : Surface.IsOfType S g 0 0)
    (x : S) : Function.Injective (MappingClassGroup.toOuterMulAut x) := by
  refine (injective_iff_map_eq_one _).2 fun m hm => ?_
  obtain ⟨⟨f, hf'⟩, rfl⟩ := QuotientGroup.mk_surjective m
  let γ : Path (f x) x := PathConnectedSpace.somePath _ _
  have h1 : (QuotientGroup.mk (f.mulAutFundamentalGroup γ) :
      OuterMulAut (FundamentalGroup.Concat S x)) = 1 :=
    (toOuterMulAut_eq_mk x f γ).symm.trans hm
  obtain ⟨c, hc⟩ := (QuotientGroup.eq_one_iff _).1 h1
  refine (QuotientGroup.eq_one_iff _).2
    (hS.isotopicThrough_one_of_conj hg f γ c.unop⁻¹ fun a => ?_)
  have h2 := congrArg MulOpposite.unop (DFunLike.congr_fun hc (MulOpposite.op a))
  simp only [MulAut.conj_apply, MulOpposite.unop_mul, MulOpposite.unop_inv,
    MulOpposite.unop_op] at h2
  rw [MulAut.conj_apply, inv_inv, mul_assoc]
  exact h2.symm

omit [PathConnectedSpace S] in
private theorem exists_homeomorph_fixing {g : ℕ} (hg : 1 ≤ g) (hS : Surface.IsOfType S g 0 0)
    (x : S) (φ : MulAut (FundamentalGroup.Concat S x)) :
    ∃ (f : S ≃ₜ S) (hf : f x = x) (c : FundamentalGroup.Concat S x), ∀ a : Path x x,
      φ (FundamentalGroup.Concat.mk a) =
        c * FundamentalGroup.Concat.mk ((a.map f.continuous).cast hf.symm hf.symm) * c⁻¹ := by
  obtain ⟨f, hf, b, hb⟩ := hS.exists_homeomorph_map_eq_conj hg (MulEquiv.op.symm φ)
  refine ⟨f, hf, MulOpposite.op b, fun a => MulOpposite.unop_injective ?_⟩
  have h := hb (fromPath (Path.Homotopic.Quotient.mk a))
  rw [MulAut.conj_apply] at h
  have hm : (FundamentalGroup.Concat.mk ((a.map f.continuous).cast hf.symm hf.symm)).unop =
      mapOfEq (f : C(S, S)) hf (fromPath (Path.Homotopic.Quotient.mk a)) := by
    rw [mapOfEq_apply]
    rfl
  rw [MulOpposite.unop_mul, MulOpposite.unop_mul, MulOpposite.unop_inv, MulOpposite.unop_op, hm, h]
  group
  rfl

private theorem surjective_toOuterMulAut {g : ℕ} (hg : 1 ≤ g) (hS : Surface.IsOfType S g 0 0)
    (x : S) : Function.Surjective (MappingClassGroup.toOuterMulAut x) := fun u => by
  obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective u
  obtain ⟨f, hf, c, hc⟩ := exists_homeomorph_fixing hg hS x φ
  let γ : Path (f x) x := (Path.refl x).cast hf rfl
  have hφ : φ = MulAut.conj c * f.mulAutFundamentalGroup γ := by
    refine MulEquiv.ext fun y => ?_
    obtain ⟨a, ha⟩ := Path.Homotopic.Quotient.mk_surjective (toPath y.unop)
    obtain rfl : FundamentalGroup.Concat.mk a = y := by rw [FundamentalGroup.Concat.mk, ha]; rfl
    rw [hc, MulAut.mul_apply, MulAut.conj_apply, mulAutFundamentalGroup_concatMk]
    congr 2
    refine concatMk_eq_concatMk (Path.Homotopic.Quotient.eq.2 ?_)
    have hγ : γ.symm = (Path.refl x).cast rfl hf := by ext t; simp [γ]
    rw [hγ]
    refine ⟨?_⟩
    exact ((Path.Homotopy.reflTrans _).trans (Path.Homotopy.transRefl _)).symm
  refine ⟨MappingClassGroup.mk f, (MappingClassGroup.toOuterMulAut_mk x f).trans ?_⟩
  rw [toOuterMulAut_eq_mk x f γ, hφ, QuotientGroup.mk_mul,
    (QuotientGroup.eq_one_iff (MulAut.conj c)).2 (MonoidHom.mem_range.2 ⟨c, rfl⟩), one_mul]

/-- The homomorphism from extended mapping classes to outer classes of `π₁` is injective.

Route: the source refers to Farb and Margalit, Chapter 8, where a homeomorphism that induces an
inner automorphism is homotopic to the identity, the surface being aspherical, and homotopic
homeomorphisms are isotopic. Here both steps are one
(`Surface.IsOfType.isotopicThrough_one_of_conj`): Baer's theorem in the form
`Canon.Baer.isSmoothlyIsotopicToId_of_inner` on the model surface, after the homeomorphism is
carried there and isotoped to a diffeomorphism (`Canon.exists_diffeomorph_areIsotopic`). -/
theorem toOuterMulAut_injective_proved {S : Type*} [TopologicalSpace S] [PathConnectedSpace S]
    {g : ℕ} (hg : 1 ≤ g) (hS : IsOfType S g 0 0) (x : S) :
    (∀ (f : S ≃ₜ S) (γ : Path x (f x)), ∃ φ : MulAut (FundamentalGroup.Concat S x),
        (∀ a : Path x x, φ (FundamentalGroup.Concat.mk a) =
          FundamentalGroup.Concat.mk (γ.trans ((a.map f.continuous).trans γ.symm))) ∧
        MappingClassGroup.toOuterMulAut x (MappingClassGroup.mk f) = QuotientGroup.mk φ) ∧
      Function.Injective (MappingClassGroup.toOuterMulAut x) :=
  ⟨exists_mulAut_formula x, injective_toOuterMulAut hg hS x⟩

/-- Each automorphism of `π₁` comes, after an inner correction, from a homeomorphism fixing the
base point, and the homomorphism on mapping classes is onto.

Route: Wang refers to Farb and Margalit, Chapter 8.  A homeomorphism up to a path is given by
`Canon.exists_homeomorph_inducing`, and an isotopy brings the base point back
(`Surface.IsOfType.exists_homeomorph_map_eq_conj`).  Departure: the surfaces are cut along annuli
that correspond under the automorphism (`Canon.exists_dualBand`,
`Canon.exists_homeomorph_of_dualBand`), in every genus `g ≥ 1`.  So the results that the proof there
cites are not used: linear maps of the torus for `g = 1`, and for `g ≥ 2` the Milnor–Švarc lemma,
the action of quasi-isometries of the hyperbolic plane on its circle at infinity, the linked points
there and the change of coordinates for chains of curves. -/
theorem toOuterMulAut_surjective_proved {S : Type*} [TopologicalSpace S] [PathConnectedSpace S]
    {g : ℕ} (hg : 1 ≤ g) (hS : IsOfType S g 0 0) (x : S) :
    (∀ φ : MulAut (FundamentalGroup.Concat S x), ∃ (f : S ≃ₜ S) (hf : f x = x)
        (c : FundamentalGroup.Concat S x), ∀ a : Path x x,
        φ (FundamentalGroup.Concat.mk a) =
          c * FundamentalGroup.Concat.mk ((a.map f.continuous).cast hf.symm hf.symm) * c⁻¹) ∧
      (∀ (f : S ≃ₜ S) (γ : Path (f x) x), ∃ φ : MulAut (FundamentalGroup.Concat S x),
        (∀ a : Path x x, φ (FundamentalGroup.Concat.mk a) =
          FundamentalGroup.Concat.mk (γ.symm.trans ((a.map f.continuous).trans γ))) ∧
        MappingClassGroup.toOuterMulAut x (MappingClassGroup.mk f) = QuotientGroup.mk φ) ∧
      Function.Surjective (MappingClassGroup.toOuterMulAut x) :=
  ⟨exists_homeomorph_fixing hg hS x, fun f γ =>
    ⟨f.mulAutFundamentalGroup γ, f.mulAutFundamentalGroup_concatMk γ,
      toOuterMulAut_eq_mk x f γ⟩,
    surjective_toOuterMulAut hg hS x⟩

/-- Extended mapping classes and outer classes of `π₁` correspond one to one.

Route: Wang refers to Farb and Margalit, Chapter 8.  For injectivity a homeomorphism inducing an
inner automorphism is homotopic to the identity there, the surface being aspherical, and then
isotopic to it by Baer's theorem; here both steps are one,
`Canon.Baer.isSmoothlyIsotopicToId_of_inner`, through
`Surface.IsOfType.isotopicThrough_one_of_conj`.
Departure: for surjectivity a homeomorphism that induces a given automorphism is built by cutting
along dual bands (`Canon.exists_homeomorph_inducing`, through
`Surface.IsOfType.exists_homeomorph_map_eq_conj`), in place of the quasi-isometries of the
hyperbolic plane used there; the torus, treated apart there, is included. -/
theorem toOuterMulAut_bijective_proved {S : Type*} [TopologicalSpace S] [PathConnectedSpace S]
    {g : ℕ} (hg : 1 ≤ g) (hS : IsOfType S g 0 0) (x : S) :
    (∀ (f : S ≃ₜ S) (γ : Path x (f x)), ∃ φ : MulAut (FundamentalGroup.Concat S x),
        (∀ a : Path x x, φ (FundamentalGroup.Concat.mk a) =
          FundamentalGroup.Concat.mk (γ.trans ((a.map f.continuous).trans γ.symm))) ∧
        MappingClassGroup.toOuterMulAut x (MappingClassGroup.mk f) = QuotientGroup.mk φ) ∧
      Function.Bijective (MappingClassGroup.toOuterMulAut x) :=
  ⟨exists_mulAut_formula x, injective_toOuterMulAut hg hS x, surjective_toOuterMulAut hg hS x⟩

section Orientation

variable {T : Type} [TopologicalSpace T]

/-- The fundamental group of a closed surface, loops multiplied in the order of concatenation, is
the standard surface group. -/
private theorem nonempty_mulEquiv_concat {g : ℕ} (hS : IsOfType T g 0 0) (x : T) :
    Nonempty (PresentedGroup {surfaceRelator g} ≃* FundamentalGroup.Concat T x) := by
  obtain ⟨D, P, -, -, -, hP, ⟨e⟩⟩ := hS
  obtain rfl := Finset.card_eq_zero.1 hP
  let e' : T ≃ₜ standard g :=
    e.trans ((Homeomorph.setCongr (by simp)).trans (Homeomorph.Set.univ _))
  obtain ⟨f⟩ := nonempty_fundamentalGroup_standard_mulEquiv g (e' x)
  exact ⟨((MulEquiv.ofBijective _ (map_homeomorph_bijective e' x)).trans f).symm.trans
    (MulEquiv.inv' (FundamentalGroup T x))⟩

open groupHomology in
private theorem outPlus_of_signs [PathConnectedSpace T] {g : ℕ} (hg : 1 ≤ g)
    (hT : IsOfType T g 0 0) (x : T) (P : (T ≃ₜ T) → Prop)
    (u : groupHomology (Rep.trivial ℤ (FundamentalGroup.Concat T x) ℤ) 2)
    (hu : ∀ c, ∃ k : ℤ, k • u = c)
    (hpos : ∀ (f : T ≃ₜ T) (γ : Path (f x) x), P f →
      map ((f.mulAutFundamentalGroup γ : MulAut (FundamentalGroup.Concat T x)) :
        FundamentalGroup.Concat T x ≃* FundamentalGroup.Concat T x).toMonoidHom
          (trivialResHom _) 2 = 𝟙 _)
    (hneg : ∀ (f : T ≃ₜ T) (γ : Path (f x) x), ¬ P f →
      map ((f.mulAutFundamentalGroup γ : MulAut (FundamentalGroup.Concat T x)) :
        FundamentalGroup.Concat T x ≃* FundamentalGroup.Concat T x).toMonoidHom
          (trivialResHom _) 2 = -𝟙 _) :
    Nonempty (groupHomology (Rep.trivial ℤ (FundamentalGroup.Concat T x) ℤ) 2 ≅
        ModuleCat.of ℤ ℤ) ∧
      (OuterMulAut.secondHomologyFixing (FundamentalGroup.Concat T x)).index = 2 ∧
      ∀ c : OuterMulAut (FundamentalGroup.Concat T x),
        c ∈ OuterMulAut.secondHomologyFixing (FundamentalGroup.Concat T x) ↔
          ∃ f : T ≃ₜ T, P f ∧
            MappingClassGroup.toOuterMulAut x (MappingClassGroup.mk f) = c := by
  obtain ⟨e⟩ := nonempty_mulEquiv_concat hT x
  obtain ⟨i⟩ := nonempty_iso_secondHomology hg e u hu
  refine ⟨⟨i⟩, index_secondHomologyFixing hg e u hu, fun c => ?_⟩
  have hmem : ∀ (f : T ≃ₜ T) (γ : Path (f x) x),
      MappingClassGroup.toOuterMulAut x (MappingClassGroup.mk f) ∈
          OuterMulAut.secondHomologyFixing (FundamentalGroup.Concat T x) ↔ P f := fun f γ => by
    rw [MappingClassGroup.toOuterMulAut_mk, toOuterMulAut_eq_mk x f γ,
      OuterMulAut.mk_mem_secondHomologyFixing_iff_mem, MulAut.mem_secondHomologyFixing_iff]
    refine ⟨fun h => of_not_not fun hP => ?_, hpos f γ⟩
    rw [hneg f γ hP] at h
    have h1 := congrArg (fun φ => i.inv ≫ φ ≫ i.hom) h
    simp only [Preadditive.neg_comp, Preadditive.comp_neg, Category.id_comp, i.inv_hom_id] at h1
    have h2 : (-1 : ℤ) = 1 := by
      simpa using congrArg (fun φ : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => φ (1 : ℤ)) h1
    omega
  constructor
  · intro hc
    obtain ⟨m, rfl⟩ := surjective_toOuterMulAut hg hT x c
    obtain ⟨⟨f, hf⟩, rfl⟩ := QuotientGroup.mk_surjective m
    exact ⟨f, (hmem f (PathConnectedSpace.somePath _ _)).1 hc, rfl⟩
  · rintro ⟨f, hP, rfl⟩
    exact (hmem f (PathConnectedSpace.somePath _ _)).2 hP

open groupHomology in
/-- An automorphism acts on an infinite cyclic second homology by a sign. -/
private theorem map_eq_id_or_eq_neg_id {G : Type} [Group G]
    (i : groupHomology (Rep.trivial ℤ G ℤ) 2 ≅ ModuleCat.of ℤ ℤ) (φ : MulAut G) :
    map (φ : G ≃* G).toMonoidHom (trivialResHom _) 2 = 𝟙 _ ∨
      map (φ : G ≃* G).toMonoidHom (trivialResHom _) 2 = -𝟙 _ := by
  let a : ∀ ψ : MulAut G, ℤ := fun ψ =>
    i.hom (map (ψ : G ≃* G).toMonoidHom (trivialResHom _) 2 (i.inv (1 : ℤ)))
  have key : ∀ (ψ : MulAut G) z, map (ψ : G ≃* G).toMonoidHom (trivialResHom _) 2 z =
      a ψ • z := fun ψ z => by
    obtain ⟨k, rfl⟩ : ∃ k : ℤ, k • i.inv (1 : ℤ) = z :=
      ⟨i.hom z, by rw [← map_zsmul]; simp⟩
    rw [map_zsmul]
    have h : map (ψ : G ≃* G).toMonoidHom (trivialResHom _) 2 (i.inv (1 : ℤ)) =
        a ψ • i.inv (1 : ℤ) := by
      conv_rhs => rw [← map_zsmul]
      simp [a]
    rw [h, smul_comm]
  have h1 : map (φ : G ≃* G).toMonoidHom (trivialResHom _) 2
      (map (φ⁻¹ : MulAut G).toMonoidHom (trivialResHom _) 2 (i.inv (1 : ℤ))) = i.inv (1 : ℤ) := by
    rw [← ConcreteCategory.comp_apply, ← map_trivialResHom_comp,
      show (φ : G ≃* G).toMonoidHom.comp (φ⁻¹ : MulAut G).toMonoidHom = MonoidHom.id G from
        MonoidHom.ext fun x => (φ : G ≃* G).apply_symm_apply x, map_trivialResHom_id]
    rfl
  rw [key, key] at h1
  have h2 : a φ * a φ⁻¹ = 1 := by
    have h3 := congrArg (fun z => i.hom z) h1
    simpa [smul_smul, map_zsmul] using h3
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' h2 with ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inl (ModuleCat.hom_ext (LinearMap.ext fun z => by simpa [h] using key φ z))
  · exact Or.inr (ModuleCat.hom_ext (LinearMap.ext fun z => by simpa [h] using key φ z))

end Orientation

/-- The second homology of the surface group is infinite cyclic, the outer classes fixing it have
index two and are the images of the orientation-preserving homeomorphisms.

Route: the theorem of Nielsen and Baer that the source quotes, that every outer class comes from a
homeomorphism, is `Surface.IsOfType.exists_homeomorph_map_eq_conj`; the identification of the
orientation-preserving ones is proved here. Singular two-cycles map onto the second homology of the
group by Hopf's construction, so the fundamental cycle generates it
(`Surface.ClosedOriented.exists_secondHomology_generator`) and a homeomorphism acts on it by its
local degree (`Surface.ClosedOriented.map_secondHomology_eq_id`,
`Surface.ClosedOriented.map_secondHomology_eq_neg_id`); the product of two homomorphisms to the
integers on the relator cycle shows infinite order and gives an automorphism acting by minus one.
The smooth structure and the orientation are pulled back from the standard surface
(`Homeomorph.exists_orientation_pullback`). Inner automorphisms are `groupHomology.map_conj_eq_id`.
Asphericity of the surface is not used. -/
theorem range_orientationPreserving_toOuterMulAut_proved {S : Type} [TopologicalSpace S]
    [PathConnectedSpace S] {g : ℕ} (hg : 1 ≤ g) (hS : IsOfType S g 0 0) (x : S) :
    (∀ (f : S ≃ₜ S) (γ : Path x (f x)), ∃ φ : MulAut (FundamentalGroup.Concat S x),
        (∀ a : Path x x, φ (FundamentalGroup.Concat.mk a) =
          FundamentalGroup.Concat.mk (γ.trans ((a.map f.continuous).trans γ.symm))) ∧
        MappingClassGroup.toOuterMulAut x (MappingClassGroup.mk f) = QuotientGroup.mk φ) ∧
      (∀ a : FundamentalGroup.Concat S x,
        groupHomology.map (MulAut.conj a : FundamentalGroup.Concat S x ≃* _).toMonoidHom
          (𝟙 (Rep.trivial ℤ (FundamentalGroup.Concat S x) ℤ)) 2 =
            𝟙 (groupHomology (Rep.trivial ℤ (FundamentalGroup.Concat S x) ℤ) 2)) ∧
      Nonempty (groupHomology (Rep.trivial ℤ (FundamentalGroup.Concat S x) ℤ) 2 ≅
        ModuleCat.of ℤ ℤ) ∧
      (∀ φ : MulAut (FundamentalGroup.Concat S x),
        groupHomology.map (φ : FundamentalGroup.Concat S x ≃* _).toMonoidHom
            (𝟙 (Rep.trivial ℤ (FundamentalGroup.Concat S x) ℤ)) 2 =
              𝟙 (groupHomology (Rep.trivial ℤ (FundamentalGroup.Concat S x) ℤ) 2) ∨
          groupHomology.map (φ : FundamentalGroup.Concat S x ≃* _).toMonoidHom
            (𝟙 (Rep.trivial ℤ (FundamentalGroup.Concat S x) ℤ)) 2 =
              -𝟙 (groupHomology (Rep.trivial ℤ (FundamentalGroup.Concat S x) ℤ) 2)) ∧
      (OuterMulAut.secondHomologyFixing (FundamentalGroup.Concat S x)).index = 2 ∧
      (∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S) (_ : IsManifold (𝓡 2) ∞ S),
        Nonempty (Manifold.Orientation (𝓡 2) S)) ∧
      ∀ [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
        (o : Manifold.Orientation (𝓡 2) S) (c : OuterMulAut (FundamentalGroup.Concat S x)),
        c ∈ OuterMulAut.secondHomologyFixing (FundamentalGroup.Concat S x) ↔
          ∃ f : S ≃ₜ S, o.HomeomorphPreserves o f ∧
            MappingClassGroup.toOuterMulAut x (MappingClassGroup.mk f) = c := by
  obtain ⟨D, P, -, -, -, hP, ⟨e₁⟩⟩ := id hS
  obtain rfl := Finset.card_eq_zero.1 hP
  let e : S ≃ₜ standard g :=
    e₁.trans ((Homeomorph.setCongr (by simp)).trans (Homeomorph.Set.univ _))
  obtain ⟨_, _, o₀, -, -, -⟩ := e.exists_orientation_pullback (standardOrientation g)
  let S₀ : ClosedOriented S g := ⟨o₀, hS⟩
  obtain ⟨u, hu, -⟩ := S₀.exists_secondHomology_generator x
  have h₀ := outPlus_of_signs hg hS x _ u (fun c => (hu c).imp fun _ hk => hk.symm)
    (fun f γ => S₀.map_secondHomology_eq_id f γ) fun f γ => S₀.map_secondHomology_eq_neg_id f γ
  obtain ⟨i⟩ := h₀.1
  refine ⟨exists_mulAut_formula x, groupHomology.map_conj_eq_id, h₀.1,
    map_eq_id_or_eq_neg_id i, h₀.2.1, ⟨‹_›, ‹_›, ⟨o₀⟩⟩, ?_⟩
  intro _ _ o
  let So : ClosedOriented S g := ⟨o, hS⟩
  exact (outPlus_of_signs hg hS x _ u (fun c => (hu c).imp fun _ hk => hk.symm)
    (fun f γ => So.map_secondHomology_eq_id f γ)
    fun f γ => So.map_secondHomology_eq_neg_id f γ).2.2

end Surface
