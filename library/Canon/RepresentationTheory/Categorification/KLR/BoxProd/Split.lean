import Canon.RepresentationTheory.Categorification.KLR.BoxProd.Additive

noncomputable section

open CategoryTheory TensorProduct

universe v w

namespace SimpleGraph

variable {I : Type*} {G : SimpleGraph I} {k : Type*} [CommRing k] {ν : I →₀ ℕ}

/-- A map of `R(ν)-mod` that is onto is an epimorphism.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
p. 25 (`R(ν)-mod`), and §3.1, pdf p. 35 (projectives).

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem KlrMod.epi_of_surjective {M N : G.KlrMod.{v} k ν} (e : M ⟶ N)
    (he : Function.Surjective e.hom.hom) : Epi e :=
  ⟨fun {_} g h hgh => ObjectProperty.hom_ext _ (GradedKlrModule.Hom.ext
    (LinearMap.ext fun y => by
      obtain ⟨x, rfl⟩ := he y
      exact congrArg (fun φ => φ.hom.hom x) hgh))⟩

namespace GradedKlrModule

variable {A B D : G.GradedKlrModule.{v} k ν}

/-- If `range f = ker g`, then `f ≫ g = 0`: an exact triple is a short complex.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35 (Grothendieck groups; the relations are the library's `exactRelations`), and
§2.5 (`K₀`).

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem comp_eq_zero_of_range_eq_ker (f : A ⟶ B) (g : B ⟶ D)
    (hfg : LinearMap.range f.hom = LinearMap.ker g.hom) : f ≫ g = 0 :=
  Hom.ext (LinearMap.ext fun x => by
    have hx : f.hom x ∈ LinearMap.ker g.hom := hfg ▸ LinearMap.mem_range_self f.hom x
    exact LinearMap.mem_ker.1 hx)

/-- The degree-`d` component: a `k`-linear map `M → M` with values in `M_d`, the identity on
`M_d` and zero on every `M_j`, `j ≠ d`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
p. 25 (graded modules).

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem exists_component_mem (M : G.GradedKlrModule.{v} k ν) (d : ℤ) :
    ∃ c : M.carrier →ₗ[k] M.carrier, (∀ x, c x ∈ M.grading d) ∧
      (∀ x ∈ M.grading d, c x = x) ∧ (∀ j ≠ d, ∀ x ∈ M.grading j, c x = 0) := by
  let := M.isInternal.chooseDecomposition
  exact ⟨(M.grading d).subtype ∘ₗ DirectSum.component k ℤ (fun d => M.grading d) d ∘ₗ
    (DirectSum.decomposeLinearEquiv M.grading).toLinearMap,
    fun _ => Submodule.coe_mem _,
    fun x hx => DirectSum.decompose_of_mem_same M.grading hx,
    fun j hj x hx => DirectSum.decompose_of_mem_ne M.grading hx hj⟩

/-- An injective grading-preserving map reflects degrees: if `f x ∈ B_d`, then `x ∈ A_d`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
p. 25 (graded modules, grading-preserving maps).

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem mem_grading_of_injective (f : A ⟶ B) (hf : Function.Injective f.hom) {d : ℤ}
    {x : A.carrier} (hx : f.hom x ∈ B.grading d) : x ∈ A.grading d := by
  obtain ⟨cA, hA0, hA1, hA2⟩ := exists_component_mem A d
  obtain ⟨cB, -, hB1, hB2⟩ := exists_component_mem B d
  have hcomm : ∀ y : A.carrier, f.hom (cA y) = cB (f.hom y) := by
    intro y
    have hy : y ∈ ⨆ j, A.grading j := by rw [A.isInternal.submodule_iSup_eq_top]; trivial
    refine Submodule.iSup_induction A.grading
      (motive := fun y => f.hom (cA y) = cB (f.hom y)) hy (fun j w hw => ?_)
      (by rw [map_zero, map_zero, map_zero]) (fun w w' hw hw' => ?_)
    · by_cases hj : j = d
      · subst hj
        rw [hA1 w hw, hB1 _ (f.map_mem _ _ hw)]
      · rw [hA2 j hj w hw, map_zero, hB2 j hj _ (f.map_mem _ _ hw)]
    · rw [map_add, map_add, hw, hw', map_add, map_add]
  have h := hcomm x
  rw [hB1 _ hx] at h
  rw [← hf h]
  exact hA0 x

/-- **An exact triple of `R(ν)-pmod` splits.** Let `A → B → D` be maps of graded `R(ν)`-modules,
`f` injective, `g` onto, `range f = ker g`, with `B` finitely generated and `D` projective in
`R(ν)-mod`. Then the short complex splits: there are grading-preserving `r : B ⟶ A`,
`s : D ⟶ B` with `f ≫ r = 𝟙`, `s ≫ g = 𝟙`, `r ≫ f + g ≫ s = 𝟙` (`s` lifts `𝟙 D` through the
epimorphism `g`; `r = f⁻¹ ∘ (𝟙 - s ∘ g)`).
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35 (`K₀(R(ν))` of `R(ν)-pmod`).

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem nonempty_splitting (hB : Module.Finite (G.KlrHull k ν.degree) B.carrier)
    (D : G.KlrPMod.{v} k ν) (f : A ⟶ B) (g : B ⟶ D.obj.obj) (hf : Function.Injective f.hom)
    (hg : Function.Surjective g.hom) (hfg : LinearMap.range f.hom = LinearMap.ker g.hom) :
    Nonempty (ShortComplex.mk f g (comp_eq_zero_of_range_eq_ker f g hfg)).Splitting := by
  let B' : G.KlrMod.{v} k ν := ⟨B, hB⟩
  let g' : B' ⟶ D.obj := ObjectProperty.homMk g
  have : Epi g' := KlrMod.epi_of_surjective g' hg
  obtain ⟨s', hs'⟩ := Projective.factors (self := D.property) (𝟙 D.obj) g'
  let s : D.obj.obj ⟶ B := s'.hom
  have hsg : s ≫ g = 𝟙 D.obj.obj := congrArg (fun φ => φ.hom) hs'
  have hsg' : ∀ y, g.hom (s.hom y) = y := fun y => congrArg (fun φ => φ.hom y) hsg
  have hgf : ∀ a, g.hom (f.hom a) = 0 := fun a =>
    LinearMap.mem_ker.1 (hfg ▸ LinearMap.mem_range_self f.hom a)
  let tl : B.carrier →ₗ[G.KlrHull k ν.degree] B.carrier := LinearMap.id - s.hom ∘ₗ g.hom
  have htl : ∀ b, tl b ∈ LinearMap.range f.hom := fun b => by
    rw [hfg, LinearMap.mem_ker]
    show g.hom (b - s.hom (g.hom b)) = 0
    rw [map_sub, hsg', sub_self]
  let rl : B.carrier →ₗ[G.KlrHull k ν.degree] A.carrier :=
    (LinearEquiv.ofInjective f.hom hf).symm.toLinearMap ∘ₗ tl.codRestrict _ htl
  have hrl : ∀ b, f.hom (rl b) = b - s.hom (g.hom b) := fun b =>
    (LinearEquiv.ofInjective_apply (f := f.hom) (h := hf) _).symm.trans
      (congrArg Subtype.val ((LinearEquiv.ofInjective f.hom hf).apply_symm_apply _))
  let r : B ⟶ A := ⟨rl, fun d b hb => mem_grading_of_injective f hf (by
    rw [hrl]
    exact sub_mem hb (s.map_mem d _ (g.map_mem d b hb)))⟩
  refine ⟨{ r := r, s := s, f_r := ?_, s_g := hsg, id := ?_ }⟩
  · refine Hom.ext (LinearMap.ext fun a => ?_)
    show rl (f.hom a) = a
    apply hf
    rw [hrl, hgf, map_zero, sub_zero]
  · refine Hom.ext (LinearMap.ext fun b => ?_)
    show f.hom (rl b) + s.hom (g.hom b) = b
    rw [hrl, sub_add_cancel]

/-- **A split short complex of graded `R(ν)`-modules is exact**: `f` injective, `g` onto,
`range f = ker g`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35 (Grothendieck groups; the relations are the library's `exactRelations`), and
§2.5 (`K₀`).

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem exact_of_splitting {S : ShortComplex (G.GradedKlrModule.{v} k ν)} (σ : S.Splitting) :
    Function.Injective S.f.hom ∧ Function.Surjective S.g.hom ∧
      LinearMap.range S.f.hom = LinearMap.ker S.g.hom := by
  have hfr : ∀ x, σ.r.hom (S.f.hom x) = x := fun x => congrArg (fun φ => φ.hom x) σ.f_r
  have hsg : ∀ y, S.g.hom (σ.s.hom y) = y := fun y => congrArg (fun φ => φ.hom y) σ.s_g
  have hid : ∀ b, S.f.hom (σ.r.hom b) + σ.s.hom (S.g.hom b) = b := fun b =>
    congrArg (fun φ => φ.hom b) σ.id
  have hfg : ∀ x, S.g.hom (S.f.hom x) = 0 := fun x => congrArg (fun φ => φ.hom x) S.zero
  refine ⟨fun x y h => by rw [← hfr x, h, hfr], fun y => ⟨σ.s.hom y, hsg y⟩, ?_⟩
  ext b
  constructor
  · rintro ⟨x, rfl⟩
    exact hfg x
  · intro hb
    refine ⟨σ.r.hom b, ?_⟩
    have := hid b
    rwa [LinearMap.mem_ker.1 hb, map_zero, add_zero] at this

/-- **A split triple gives a relation of the Grothendieck group**: for a family `F` of graded
`R(ν)`-modules and a splitting of a short complex `F A → F B → F D`, the element
`[B] - [A] - [D]` lies in `exactRelations F` (the relations that define `K₀` and `G₀`).
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35 (Grothendieck groups).

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem sub_mem_exactRelations_of_splitting {C : Type*} (F : C → G.GradedKlrModule.{v} k ν)
    {A' B' D' : C} {f : F A' ⟶ F B'} {g : F B' ⟶ F D'} {w : f ≫ g = 0}
    (σ : (ShortComplex.mk f g w).Splitting) :
    FreeAbelianGroup.of B' - FreeAbelianGroup.of A' - FreeAbelianGroup.of D' ∈
      exactRelations F := by
  obtain ⟨hf, hg, hfg⟩ := exact_of_splitting σ
  exact AddSubgroup.subset_closure ⟨A', B', D', f, g, hf, hg, hfg, rfl⟩

/-- **An additive functor keeps exact triples of `R(ν)-pmod` exact**: for `F` an additive functor
from graded `R(ν)`-modules to graded `R(μ)`-modules (such as `M ↦ Ind_{ν,ν′}(M ⊠ Q)`) and an exact
triple `A → B → D` (`B` finitely generated, `D` in `R(ν)-pmod`), `F A → F B → F D` is exact.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem map_exact_of_additive {μ : I →₀ ℕ}
    (F : G.GradedKlrModule.{v} k ν ⥤ G.GradedKlrModule.{w} k μ) [F.Additive]
    (hB : Module.Finite (G.KlrHull k ν.degree) B.carrier) (D : G.KlrPMod.{v} k ν) (f : A ⟶ B)
    (g : B ⟶ D.obj.obj) (hf : Function.Injective f.hom) (hg : Function.Surjective g.hom)
    (hfg : LinearMap.range f.hom = LinearMap.ker g.hom) :
    Function.Injective (F.map f).hom ∧ Function.Surjective (F.map g).hom ∧
      LinearMap.range (F.map f).hom = LinearMap.ker (F.map g).hom := by
  obtain ⟨σ⟩ := nonempty_splitting hB D f g hf hg hfg
  exact exact_of_splitting (σ.map F)

end GradedKlrModule

namespace GradedKlrPairModule

variable {ν₁ ν₂ : I →₀ ℕ}

/-- **A split short complex of graded `R(ν₁) ⊗ R(ν₂)`-modules is exact**: `f` injective, `g` onto,
`range f = ker g`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35 (`R(ν) ⊗ R(ν′)-mod`).

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem exact_of_splitting {S : ShortComplex (G.GradedKlrPairModule.{v} k ν₁ ν₂)}
    (σ : S.Splitting) :
    Function.Injective S.f.hom ∧ Function.Surjective S.g.hom ∧
      LinearMap.range S.f.hom = LinearMap.ker S.g.hom := by
  have hfr : ∀ x, σ.r.hom (S.f.hom x) = x := fun x => congrArg (fun φ => φ.hom x) σ.f_r
  have hsg : ∀ y, S.g.hom (σ.s.hom y) = y := fun y => congrArg (fun φ => φ.hom y) σ.s_g
  have hid : ∀ b, S.f.hom (σ.r.hom b) + σ.s.hom (S.g.hom b) = b := fun b =>
    congrArg (fun φ => φ.hom b) σ.id
  have hfg : ∀ x, S.g.hom (S.f.hom x) = 0 := fun x => congrArg (fun φ => φ.hom x) S.zero
  refine ⟨fun x y h => by rw [← hfr x, h, hfr], fun y => ⟨σ.s.hom y, hsg y⟩, ?_⟩
  ext b
  constructor
  · rintro ⟨x, rfl⟩
    exact hfg x
  · intro hb
    refine ⟨σ.r.hom b, ?_⟩
    have := hid b
    rwa [LinearMap.mem_ker.1 hb, map_zero, add_zero] at this

end GradedKlrPairModule

namespace GradedKlrModule

variable {A B : G.GradedKlrModule.{v} k ν}

/-- **An additive functor to pair modules keeps exact triples of `R(ν)-pmod` exact**: for `F` an
additive functor from graded `R(ν)`-modules to graded `R(ν₁) ⊗ R(ν₂)`-modules (such as
`M ↦ M ⊠ Q`) and an exact triple `A → B → D` (`B` finitely generated, `D` in `R(ν)-pmod`),
`F A → F B → F D` is exact.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf pp. 35–36 (`[Ind](x₁, x₂)`, the class of `Ind(P ⊠ Q)`).

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem map_exact_of_additive_pair {ν₁ ν₂ : I →₀ ℕ}
    (F : G.GradedKlrModule.{v} k ν ⥤ G.GradedKlrPairModule.{w} k ν₁ ν₂) [F.Additive]
    (hB : Module.Finite (G.KlrHull k ν.degree) B.carrier) (D : G.KlrPMod.{v} k ν) (f : A ⟶ B)
    (g : B ⟶ D.obj.obj) (hf : Function.Injective f.hom) (hg : Function.Surjective g.hom)
    (hfg : LinearMap.range f.hom = LinearMap.ker g.hom) :
    Function.Injective (F.map f).hom ∧ Function.Surjective (F.map g).hom ∧
      LinearMap.range (F.map f).hom = LinearMap.ker (F.map g).hom := by
  obtain ⟨σ⟩ := nonempty_splitting hB D f g hf hg hfg
  exact GradedKlrPairModule.exact_of_splitting (σ.map F)

end GradedKlrModule

end SimpleGraph

namespace SimpleGraph

variable {I : Type*} {G : SimpleGraph I} {k : Type*} [CommRing k]

namespace GradedKlrModule

variable {ν ν' : I →₀ ℕ}

/-- **`M ⊠ N` is finitely generated** over `R(ν) ⊗ R(ν′)` when `M` and `N` are finitely generated
(by the `m ⊗ n`, `m`, `n` running over generating sets).
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35 (`R(ν) ⊗ R(ν′)-mod`), p. 36 (`Ind_{ν,ν′} Y ⊗ Y′`; `⊠` is the library's sign).

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem boxProd_finite {M : G.GradedKlrModule.{v} k ν} {N : G.GradedKlrModule.{v} k ν'}
    (hM : Module.Finite (G.KlrHull k ν.degree) M.carrier)
    (hN : Module.Finite (G.KlrHull k ν'.degree) N.carrier) :
    Module.Finite (G.KlrPairHull k ν ν') (M.boxProd N).carrier := by
  obtain ⟨S, hS⟩ := hM.fg_top
  obtain ⟨T, hT⟩ := hN.fg_top
  let W : Submodule (G.KlrPairHull k ν ν') (M.boxProd N).carrier :=
    Submodule.span _ (Set.image2 (fun m n => (m ⊗ₜ[k] n : M.carrier ⊗[k] N.carrier)) S T)
  have hsn : ∀ s ∈ S, ∀ n : N.carrier, (s ⊗ₜ[k] n : M.carrier ⊗[k] N.carrier) ∈ W := by
    intro s hs n
    have hn : n ∈ Submodule.span (G.KlrHull k ν'.degree) (T : Set N.carrier) :=
      hT ▸ Submodule.mem_top
    induction hn using Submodule.span_induction with
    | mem t ht => exact Submodule.subset_span ⟨s, hs, t, ht, rfl⟩
    | zero => rw [TensorProduct.tmul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [TensorProduct.tmul_add]; exact add_mem hx hy
    | smul b x _ hx =>
      have h := W.smul_mem ((1 : G.KlrHull k ν.degree) ⊗ₜ[k] b) hx
      have e : boxAct M N ((1 : G.KlrHull k ν.degree) ⊗ₜ[k] b) (s ⊗ₜ[k] x) =
          s ⊗ₜ[k] (b • x) := by
        rw [boxAct_one_tmul, boxActR_tmul]
      rw [← e]
      exact h
  have hmn : ∀ (m : M.carrier) (n : N.carrier), (m ⊗ₜ[k] n : M.carrier ⊗[k] N.carrier) ∈ W := by
    intro m n
    have hm : m ∈ Submodule.span (G.KlrHull k ν.degree) (S : Set M.carrier) :=
      hS ▸ Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem s hs => exact hsn s hs n
    | zero => rw [TensorProduct.zero_tmul]; exact zero_mem _
    | add x y _ _ hx hy => rw [TensorProduct.add_tmul]; exact add_mem hx hy
    | smul a x _ hx =>
      have h := W.smul_mem (a ⊗ₜ[k] (1 : G.KlrHull k ν'.degree)) hx
      have e : boxAct M N (a ⊗ₜ[k] (1 : G.KlrHull k ν'.degree)) (x ⊗ₜ[k] n) =
          (a • x) ⊗ₜ[k] n := by
        rw [boxAct_tmul_one, boxActL_tmul]
      rw [← e]
      exact h
  have hfin : (Set.image2 (fun m n => (m ⊗ₜ[k] n : M.carrier ⊗[k] N.carrier)) (S : Set M.carrier)
      (T : Set N.carrier)).Finite := S.finite_toSet.image2 _ T.finite_toSet
  have hW : W = ⊤ := eq_top_iff.2 fun x _ =>
    TensorProduct.induction_on (motive := fun x => x ∈ W) (x : M.carrier ⊗[k] N.carrier)
      (zero_mem _) hmn fun x y hx hy => add_mem hx hy
  exact ⟨Submodule.fg_def.2 ⟨_, hfin, hW⟩⟩

end GradedKlrModule

namespace GradedKlrPairModule

variable {ν₁ ν₂ : I →₀ ℕ}

/-- The degree-`d` component of a graded `R(ν₁) ⊗ R(ν₂)`-module: a `k`-linear map `M → M` with
values in `M_d`, the identity on `M_d` and zero on every `M_j`, `j ≠ d`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35 (`R(ν) ⊗ R(ν′)-mod`).

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem exists_component_mem (M : G.GradedKlrPairModule.{v} k ν₁ ν₂) (d : ℤ) :
    ∃ c : M.carrier →ₗ[k] M.carrier, (∀ x, c x ∈ M.grading d) ∧
      (∀ x ∈ M.grading d, c x = x) ∧ (∀ j ≠ d, ∀ x ∈ M.grading j, c x = 0) := by
  let := M.isInternal.chooseDecomposition
  exact ⟨(M.grading d).subtype ∘ₗ DirectSum.component k ℤ (fun d => M.grading d) d ∘ₗ
    (DirectSum.decomposeLinearEquiv M.grading).toLinearMap,
    fun _ => Submodule.coe_mem _,
    fun x hx => DirectSum.decompose_of_mem_same M.grading hx,
    fun j hj x hx => DirectSum.decompose_of_mem_ne M.grading hx hj⟩

/-- The image of a grading-preserving map of pair modules is a graded submodule: if `y ∈ N_d`,
`z ∈ ⨆_{j ≠ d} N_j` and `z - y ∈ e(M)`, then `y ∈ e(M)`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem mem_range_of_sub_mem {M N : G.GradedKlrPairModule.{v} k ν₁ ν₂} (e : M ⟶ N) {d : ℤ}
    {y z : N.carrier} (hy : y ∈ N.grading d) (hz : z ∈ ⨆ (j : ℤ) (_ : j ≠ d), N.grading j)
    (hzy : z - y ∈ LinearMap.range e.hom) : y ∈ LinearMap.range e.hom := by
  obtain ⟨cN, -, hN1, hN2⟩ := exists_component_mem N d
  obtain ⟨x, hx⟩ := hzy
  have hxM : x ∈ ⨆ j, M.grading j := by rw [M.isInternal.submodule_iSup_eq_top]; trivial
  obtain ⟨cM, -, hM1, hM2⟩ := exists_component_mem M d
  have hcomm : ∀ x : M.carrier, x ∈ ⨆ j, M.grading j → e.hom (cM x) = cN (e.hom x) := by
    intro x hx
    refine Submodule.iSup_induction M.grading
      (motive := fun x => e.hom (cM x) = cN (e.hom x)) hx (fun j w hw => ?_)
      (by rw [map_zero, map_zero, map_zero]) (fun w w' hw hw' => ?_)
    · by_cases hj : j = d
      · subst hj
        rw [hM1 w hw, hN1 _ (e.map_mem _ _ hw)]
      · rw [hM2 j hj w hw, map_zero, hN2 j hj _ (e.map_mem _ _ hw)]
    · rw [map_add, map_add, hw, hw', map_add, map_add]
  have hz0 : cN z = 0 := by
    have hle : (⨆ (j : ℤ) (_ : j ≠ d), N.grading j) ≤ LinearMap.ker cN :=
      iSup₂_le fun j hj w hw => LinearMap.mem_ker.2 (hN2 j hj w hw)
    exact LinearMap.mem_ker.1 (hle hz)
  have h1 := congrArg cN hx
  change cN (e.hom x) = cN (z - y) at h1
  rw [← hcomm x hxM, map_sub, hz0, hN1 y hy, zero_sub] at h1
  exact ⟨-(cM x), by rw [map_neg, h1, neg_neg]⟩

end GradedKlrPairModule

/-- An epimorphism of `R(ν₁) ⊗ R(ν₂)-mod` is onto: its graded cokernel `N / e(M)` (graded by the
images of the `N_d`), finitely generated, is zero.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35 (`R(ν) ⊗ R(ν′)-mod`; projectives).

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem KlrPairMod.surjective_of_epi {ν₁ ν₂ : I →₀ ℕ} {M N : G.KlrPairMod.{v} k ν₁ ν₂}
    (e : M ⟶ N) [Epi e] : Function.Surjective e.hom.hom := by
  let _ : Ring (G.KlrPairHull k ν₁ ν₂) := Algebra.TensorProduct.instRing
  have := N.property
  let Qg : G.GradedKlrPairModule.{v} k ν₁ ν₂ :=
    { carrier := N.obj.carrier ⧸ LinearMap.range e.hom.hom
      grading := fun d =>
        (N.obj.grading d).map ((LinearMap.range e.hom.hom).mkQ.restrictScalars k)
      isInternal := by
        rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
        constructor
        · intro d
          rw [Submodule.disjoint_def]
          rintro _ ⟨y, hy, rfl⟩ hq
          simp_rw [← Submodule.map_iSup] at hq
          obtain ⟨z, hz, hzy⟩ := hq
          exact (Submodule.Quotient.mk_eq_zero _).2 (GradedKlrPairModule.mem_range_of_sub_mem
            e.hom hy hz ((Submodule.Quotient.eq _).1 hzy))
        · rw [← Submodule.map_iSup, N.obj.isInternal.submodule_iSup_eq_top, Submodule.map_top,
            LinearMap.range_eq_top]
          intro q
          obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
          exact ⟨y, rfl⟩
      genL_smul_mem := fun g d q => by
        rintro ⟨y, hy, rfl⟩
        exact ⟨_, N.obj.genL_smul_mem g d y hy, rfl⟩
      genR_smul_mem := fun g d q => by
        rintro ⟨y, hy, rfl⟩
        exact ⟨_, N.obj.genR_smul_mem g d y hy, rfl⟩
      unit_smul := fun q => by
        induction q using Submodule.Quotient.induction_on with
        | H y => rw [← Submodule.Quotient.mk_smul, N.obj.unit_smul] }
  let Q : G.KlrPairMod.{v} k ν₁ ν₂ := ⟨Qg, Module.Finite.quotient _ _⟩
  let π : N ⟶ Q := ObjectProperty.homMk ⟨(LinearMap.range e.hom.hom).mkQ, fun d y hy =>
    ⟨y, hy, rfl⟩⟩
  have h : e ≫ π = e ≫ 0 := ObjectProperty.hom_ext _ (GradedKlrPairModule.Hom.ext
    (LinearMap.ext fun x => (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩))
  intro y
  have := congrArg (fun g => g.hom.hom y) ((cancel_epi e).1 h)
  exact (Submodule.Quotient.mk_eq_zero _).1 this

/-- An object `P` of `R(ν)-pmod` is a retract of every `F` of `R(ν)-mod` that maps onto it: a
section of the onto map `F → P` exists by projectivity.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35 (`R(ν)-pmod`).

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem KlrPMod.nonempty_retract {ν : I →₀ ℕ} (P : G.KlrPMod.{v} k ν) {F : G.KlrMod.{v} k ν}
    (π : F ⟶ P.obj) (hπ : Function.Surjective π.hom.hom) : Nonempty (Retract P.obj F) := by
  have : Epi π := KlrMod.epi_of_surjective π hπ
  obtain ⟨s, hs⟩ := Projective.factors (self := P.property) (𝟙 P.obj) π
  exact ⟨⟨s, π, hs⟩⟩

namespace GradedKlrModule

variable {ν ν' : I →₀ ℕ}

/-- The object `M ⊠ N` of `R(ν) ⊗ R(ν′)-mod`, for `M`, `N` finitely generated.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35 (`R(ν) ⊗ R(ν′)-mod`), p. 36 (`Ind_{ν,ν′} Y ⊗ Y′`; `⊠` is the library's sign).

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
abbrev boxProdMod (M : G.KlrMod.{v} k ν) (N : G.KlrMod.{v} k ν') : G.KlrPairMod.{v} k ν ν' :=
  ⟨M.obj.boxProd N.obj, boxProd_finite M.property N.property⟩

/-- `⊠` of two retracts is a retract: `M ⊠ N` is a retract of `F ⊠ F'` when `M` is a retract of
`F` and `N` of `F'` (by `(r ⊠ r') ∘ (i ⊠ i') = (r ∘ i) ⊠ (r' ∘ i') = id`).
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
def boxProdRetract {M F : G.KlrMod.{v} k ν} {N F' : G.KlrMod.{v} k ν'} (h : Retract M F)
    (h' : Retract N F') : Retract (boxProdMod M N) (boxProdMod F F') where
  i := ObjectProperty.homMk (boxProdMap h.i.hom h'.i.hom)
  r := ObjectProperty.homMk (boxProdMap h.r.hom h'.r.hom)
  retract := ObjectProperty.hom_ext _ <| by
    refine (boxProdMap_comp h.i.hom h.r.hom h'.i.hom h'.r.hom).symm.trans ?_
    rw [show h.i.hom ≫ h.r.hom = 𝟙 M.obj from congrArg (fun φ => φ.hom) h.retract,
      show h'.i.hom ≫ h'.r.hom = 𝟙 N.obj from congrArg (fun φ => φ.hom) h'.retract,
      boxProdMap_id]
    rfl

/-- **Projectivity of `P ⊠ Q` reduces to covers.** For `P` in `R(ν)-pmod`, `Q` in
`R(ν′)-pmod`, and `F`, `F'` finitely generated with maps onto `P`, `Q`: if `F ⊠ F'` is projective
in `R(ν) ⊗ R(ν′)-mod`, so is `P ⊠ Q` (a retract of it).
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35 (`R(ν) ⊗ R(ν′)-mod`), p. 36 (`Ind_{ν,ν′} Y ⊗ Y′`; `⊠` is the notation used here).

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem boxProd_projective_of_cover (P : G.KlrPMod.{v} k ν) (Q : G.KlrPMod.{v} k ν')
    {F : G.KlrMod.{v} k ν} {F' : G.KlrMod.{v} k ν'} (π : F ⟶ P.obj) (π' : F' ⟶ Q.obj)
    (hπ : Function.Surjective π.hom.hom) (hπ' : Function.Surjective π'.hom.hom)
    [Projective (boxProdMod F F')] : Projective (boxProdMod P.obj Q.obj) := by
  obtain ⟨h⟩ := KlrPMod.nonempty_retract P π hπ
  obtain ⟨h'⟩ := KlrPMod.nonempty_retract Q π' hπ'
  exact (boxProdRetract h h').projective

end GradedKlrModule

end SimpleGraph
