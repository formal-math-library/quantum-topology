import Canon.RepresentationTheory.Soergel.Classical.Character
import Canon.RepresentationTheory.Soergel.Classical.Basic.GradedGraph
import Canon.RepresentationTheory.Soergel.Bimodule.StandardFiltration.Sanity
import Canon.RepresentationTheory.Hecke.KazhdanLusztig.Basis.Sanity
import Canon.Lemmas.ComplementaryLemmas.Soergel.SixValent
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Homology.Double
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.CategoryTheory.Abelian.LeftDerived

universe u v

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module TensorProduct LaurentPolynomial
open ZeroObject ChangeOfRings
open CoxeterSystem (braidWord)

namespace CategoryTheory.Soergel.Sanity

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C] [HasShift C ℤ]
  {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (bs : List B → C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-- The only reduced expression of `1` is the empty one. -/
theorem eq_nil_of_wordProd_eq_one {ω : List B} (hω : cs.IsReduced ω) (h1 : cs.wordProd ω = 1) :
    ω = [] := by
  have := hω.eq
  rw [h1, cs.length_one] at this
  exact List.length_eq_zero_iff.mp this.symm

/-- `B_1 = B_∅ = R`: an indecomposable `B_∅` is the indecomposable Soergel bimodule of `1`. -/
theorem isIndecomposableSoergel_one (h : Indecomposable (bs [])) :
    IsIndecomposableSoergel cs bs 1 (bs []) := by
  refine ⟨h, fun ω hω h1 ↦ ?_, fun ω m Y hlt ↦ ?_⟩
  · obtain rfl := eq_nil_of_wordProd_eq_one cs hω h1
    exact ⟨0, ⟨isoBiprodZero (isZero_zero C)⟩⟩
  · rw [cs.length_one] at hlt
    exact absurd hlt (Nat.not_lt_zero _)

/-- An indecomposable Soergel bimodule `B_x` is nonzero. -/
theorem not_isZero_of_isIndecomposableSoergel {x : W} {X : C}
    (hX : IsIndecomposableSoergel cs bs x X) : ¬ IsZero X :=
  hX.1.1

/-- For `ℓ(x) > 0` no shift of `B_x` is a summand of `B_∅ = R`. -/
theorem isEmpty_nil_of_isIndecomposableSoergel {x : W} {X : C}
    (hX : IsIndecomposableSoergel cs bs x X) (hx : 0 < cs.length x) (m : ℤ) (Y : C) :
    IsEmpty (bs [] ≅ X⟦m⟧ ⊞ Y) :=
  hX.2.2 [] m Y hx

/-- Degenerate ambient: if `B_∅ = 0`, nothing is `B_1` (`B_1` must be a nonzero summand of
`B_∅`). -/
theorem not_isIndecomposableSoergel_one_of_isZero (h : IsZero (bs [])) (X : C) :
    ¬ IsIndecomposableSoergel cs bs 1 X := by
  rintro ⟨hX, hsum, -⟩
  obtain ⟨Y, ⟨e⟩⟩ := hsum [] (by simp [CoxeterSystem.IsReduced]) cs.wordProd_nil
  exact hX.1 (IsZero.of_mono biprod.inl (h.of_iso e.symm))

omit [HasFiniteBiproducts C] in
/-- `B_∅ = 0`: the ideal of the empty set of `W` is zero. -/
theorem ideal_empty (X Y : C) : ideal cs bs ∅ X Y = ⊥ := by
  rw [ideal, AddSubgroup.closure_eq_bot_iff]
  rintro f ⟨ω, m, g, g', -, h, -⟩
  simp at h

omit [HasFiniteBiproducts C] in
/-- The identity of `B_ω`, `ω` reduced with `π(ω) ∈ I`, lies in `B_I`. -/
theorem id_mem_ideal {I : Set W} {ω : List B} (hω : cs.IsReduced ω) (hI : cs.wordProd ω ∈ I) :
    𝟙 (bs ω) ∈ ideal cs bs I (bs ω) (bs ω) :=
  AddSubgroup.subset_closure ⟨ω, 0, (shiftFunctorZero C ℤ).inv.app _,
    (shiftFunctorZero C ℤ).hom.app _, hω, hI, by simp⟩

omit [HasFiniteBiproducts C] in
/-- `B_I` is closed under postcomposition. -/
theorem comp_mem_ideal {I : Set W} {X Y Z : C} {f : X ⟶ Y} (hf : f ∈ ideal cs bs I X Y)
    (g : Y ⟶ Z) : f ≫ g ∈ ideal cs bs I X Z := by
  induction hf using AddSubgroup.closure_induction with
  | mem f hf =>
    obtain ⟨ω, m, a, b, hω, hI, rfl⟩ := hf
    exact AddSubgroup.subset_closure ⟨ω, m, a, b ≫ g, hω, hI, by simp⟩
  | zero => simp
  | add f f' _ _ h h' => rw [Preadditive.add_comp]; exact add_mem h h'
  | neg f _ h => rw [Preadditive.neg_comp]; exact neg_mem h

/-- `1` is the bottom of the Bruhat order. -/
theorem one_bruhatLE (w : W) : cs.BruhatLE 1 w := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  induction ω using List.reverseRecOn with
  | nil => exact Relation.ReflTransGen.refl
  | append_singleton ω s ih =>
    have hred : cs.IsReduced ω := by simpa using hω.take ω.length
    refine (ih hred).tail ⟨cs.simple s, cs.isReflection_simple s, by
      simp [CoxeterSystem.wordProd_append], ?_⟩
    have h1 : cs.length (cs.wordProd (ω ++ [s])) = ω.length + 1 := by
      simpa [CoxeterSystem.IsReduced] using hω
    have h2 : cs.length (cs.wordProd ω) = ω.length := hred
    omega

/-- In `B^{≥x}`, morphisms differing by a map through `B_ω`, `x ≰ π(ω)`, are identified. -/
theorem quotientGE_map_eq (x : W) {X Y : AddB bs} (f₁ f₂ : X ⟶ Y) {ω : List B}
    (hω : cs.IsReduced ω) (hx : ¬ cs.BruhatLE x (cs.wordProd ω)) (m : ℤ)
    (g : X.obj ⟶ (bs ω)⟦m⟧) (g' : (bs ω)⟦m⟧ ⟶ Y.obj)
    (hf : (IsAddB bs).ι.map f₁ - (IsAddB bs).ι.map f₂ = g ≫ g') :
    (Quotient.functor _ : AddB bs ⥤ QuotientGE cs bs x).map f₁ =
      (Quotient.functor _ : AddB bs ⥤ QuotientGE cs bs x).map f₂ :=
  Quotient.sound _ (by rw [hf]; exact AddSubgroup.subset_closure ⟨ω, m, g, g', hω, hx, rfl⟩)

/-- The relation defining `B^{≥x}` is compatible with postcomposition. -/
theorem quotientGE_rel_comp (x : W) {X Y Z : AddB bs} (f₁ f₂ : X ⟶ Y) (k : Y ⟶ Z)
    (hf : (IsAddB bs).ι.map f₁ - (IsAddB bs).ι.map f₂ ∈
      ideal cs bs {y | ¬ cs.BruhatLE x y} X.obj Y.obj) :
    (Quotient.functor _ : AddB bs ⥤ QuotientGE cs bs x).map (f₁ ≫ k) =
      (Quotient.functor _ : AddB bs ⥤ QuotientGE cs bs x).map (f₂ ≫ k) :=
  Quotient.sound _ (by
    rw [Functor.map_comp, Functor.map_comp, ← Preadditive.sub_comp]
    exact comp_mem_ideal cs bs hf _)

/-- Degenerate case `B^{≥1} = B`: `≱1 = ∅`, so the quotient functor `B → B^{≥1}` is faithful. -/
theorem quotientGE_one_faithful :
    (Quotient.functor _ : AddB bs ⥤ QuotientGE cs bs 1).Faithful := by
  have hI : {y : W | ¬ cs.BruhatLE 1 y} = ∅ :=
    Set.eq_empty_of_forall_notMem fun y hy ↦ hy (one_bruhatLE cs y)
  constructor
  intro X Y f g hfg
  have key : ∀ f g : X ⟶ Y, HomRel.CompClosure (C := AddB bs) (fun X Y f g ↦
      (IsAddB bs).ι.map f - (IsAddB bs).ι.map g ∈
        ideal cs bs {y | ¬ cs.BruhatLE 1 y} X.obj Y.obj) f g → f = g := by
    rintro _ _ ⟨_, _, a, m₁, m₂, b, hm⟩
    rw [hI, ideal_empty, AddSubgroup.mem_bot, sub_eq_zero] at hm
    rw [(IsAddB bs).ι.map_injective hm]
  have hE := Quot.eqvGen_exact hfg
  clear hfg
  induction hE with
  | rel _ _ h => exact key _ _ h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end CategoryTheory.Soergel.Sanity

namespace CoxeterSystem.Sanity

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {k A : Type u}
  [CommRing k] [CommRing A] [Algebra k A] (ρ : W →* A ≃ₐ[k] A) (ε : A →ₐ[k] k)

/-- `D_∅ = k`: the kernel of the augmentation acts by zero on `D_∅`. -/
theorem soergelModule_nil_smul {a : A} (ha : ε a = 0) (n : cs.soergelModule ρ ε []) :
    a • n = 0 := by
  change ε a * (show k from n) = 0
  rw [ha, zero_mul]

/-- `D_{ωs} = C ⊗_{C^s} D_ω`: the last letter is tensored on the outside. -/
theorem soergelModule_concat (ω : List B) (s : B) :
    cs.soergelModule ρ ε (ω ++ [s]) =
      (ModuleCat.extendScalars (AlgHom.equalizer (ρ (cs.simple s)).toAlgHom
        (AlgHom.id k A)).val.toRingHom).obj ((ModuleCat.restrictScalars
          (AlgHom.equalizer (ρ (cs.simple s)).toAlgHom (AlgHom.id k A)).val.toRingHom).obj
            (cs.soergelModule ρ ε ω)) := by
  unfold CoxeterSystem.soergelModule
  rw [List.foldl_append]
  rfl

/-- Every `D_ω` is a Soergel module. -/
theorem isSoergelModule_soergelModule (ω : List B) :
    cs.IsSoergelModule ρ ε (cs.soergelModule ρ ε ω) :=
  ⟨1, fun _ ↦ ω, 0, ⟨biproductUniqueIso _ ≪≫ isoBiprodZero (isZero_zero _)⟩⟩

/-- Soergel modules are closed under direct summands. -/
theorem isSoergelModule_of_summand {N N₀ Q : ModuleCat.{u} A} (hN : cs.IsSoergelModule ρ ε N)
    (e : N ≅ Q ⊞ N₀) : cs.IsSoergelModule ρ ε Q := by
  obtain ⟨n, ω, N', ⟨f⟩⟩ := hN
  exact ⟨n, ω, N₀ ⊞ N', ⟨f ≪≫ biprod.mapIso e (Iso.refl _) ≪≫ biprod.associator _ _ _⟩⟩

/-- Non-instance: if every `D_ω` is `0`, every Soergel module is `0` (a summand of a finite sum of
zero modules). -/
theorem isZero_of_isSoergelModule (h : ∀ ω, IsZero (cs.soergelModule ρ ε ω)) {N : ModuleCat.{u} A}
    (hN : cs.IsSoergelModule ρ ε N) : IsZero N := by
  obtain ⟨n, ω, N', ⟨e⟩⟩ := hN
  let F := fun a ↦ cs.soergelModule ρ ε (ω a)
  have hZ : IsZero (⨁ F) := by
    rw [IsZero.iff_id_eq_zero, ← biproduct.total]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [(h (ω j)).eq_zero_of_tgt (biproduct.π F j), zero_comp]
  exact IsZero.of_mono biprod.inl (hZ.of_iso e.symm)

/-- `D_1 = D_∅ = k`: an indecomposable `D_∅` is the indecomposable Soergel module of `1`. -/
theorem isIndecomposableSoergelModule_one (h : Indecomposable (cs.soergelModule ρ ε [])) :
    cs.IsIndecomposableSoergelModule ρ ε 1 (cs.soergelModule ρ ε []) := by
  refine ⟨h, fun ω hω h1 ↦ ?_, fun ω N' hlt ↦ ?_⟩
  · obtain rfl := CategoryTheory.Soergel.Sanity.eq_nil_of_wordProd_eq_one cs hω h1
    exact ⟨0, ⟨isoBiprodZero (isZero_zero _)⟩⟩
  · rw [cs.length_one] at hlt
    exact absurd hlt (Nat.not_lt_zero _)

/-- Degenerate: if `D_∅ = k = 0` (e.g. `k` the zero ring), no module is `D_1`. -/
theorem not_isIndecomposableSoergelModule_one_of_isZero (h : IsZero (cs.soergelModule ρ ε []))
    (N : ModuleCat.{u} A) : ¬ cs.IsIndecomposableSoergelModule ρ ε 1 N := by
  rintro ⟨hN, hsum, -⟩
  obtain ⟨N', ⟨e⟩⟩ := hsum [] (by simp [CoxeterSystem.IsReduced]) cs.wordProd_nil
  exact hN.1 (IsZero.of_mono biprod.inl (h.of_iso e.symm))

end CoxeterSystem.Sanity

namespace SymmetricAlgebra.Sanity

variable (k V : Type u) [CommRing k] [AddCommGroup V] [Module k V]

/-- `f ⊗ g ↦ ε(f) g`, the ring map `c` extends scalars along. -/
noncomputable abbrev augRingHom :
    SymmetricAlgebra k V ⊗[k] SymmetricAlgebra k V →+* SymmetricAlgebra k V :=
  (Algebra.TensorProduct.productMap ((Algebra.ofId k _).comp
    (SymmetricAlgebra.algebraMapInv (R := k) (M := V)))
      (AlgHom.id k (SymmetricAlgebra k V))).toRingHom

/-- `c` is extension of scalars along a ring map killing the left `𝔥^* ⊆ R_+`: in `c(M)`,
`1 ⊗ (φ m) = π(φ ⊗ 1) ⊗ m = 0`. -/
theorem leftAugmentation_kills_left : ∃ π : SymmetricAlgebra k V ⊗[k] SymmetricAlgebra k V →+*
    SymmetricAlgebra k V, leftAugmentation k V = ModuleCat.extendScalars π ∧
      ∀ φ : V, π (ι k V φ ⊗ₜ[k] 1) = 0 :=
  ⟨augRingHom k V, rfl, fun φ ↦ by simp [augRingHom, SymmetricAlgebra.algebraMapInv_ι]⟩

/-- `c` is extension of scalars along a ring map fixing the right action: in `c(M)`,
`1 ⊗ (m g) = g · (1 ⊗ m)`. -/
theorem leftAugmentation_keeps_right : ∃ π : SymmetricAlgebra k V ⊗[k] SymmetricAlgebra k V →+*
    SymmetricAlgebra k V, leftAugmentation k V = ModuleCat.extendScalars π ∧
      ∀ g : SymmetricAlgebra k V, π (1 ⊗ₜ[k] g) = g :=
  ⟨augRingHom k V, rfl, fun g ↦ by simp [augRingHom]⟩

end SymmetricAlgebra.Sanity

namespace CategoryTheory.Sanity

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasShift D ℤ] (P : D)

/-- `V` intertwines the twist with the grading shift: `V(G⟨1⟩)_n ≅ V(G)_{1+n}`. -/
theorem freeMonodromicHomPiece_shift (n : ℤ) (G : D) :
    Nonempty ((freeMonodromicHomPiece P (1 + n)).obj G ≅
      (freeMonodromicHomPiece P n).obj (G⟦(1 : ℤ)⟧)) :=
  ⟨(preadditiveCoyoneda.obj (Opposite.op P)).mapIso ((shiftFunctorAdd' D 1 n (1 + n) rfl).app G)⟩

/-- `V(G)_0 ≅ Hom(P, G)`. -/
theorem freeMonodromicHomPiece_zero (G : D) :
    Nonempty ((freeMonodromicHomPiece P 0).obj G ≅
      (preadditiveCoyoneda.obj (Opposite.op P)).obj G) :=
  ⟨(preadditiveCoyoneda.obj (Opposite.op P)).mapIso ((shiftFunctorZero D ℤ).app G)⟩

/-- The graded pieces of `V(G)` are the `Hom(P, G⟨n⟩)`. -/
theorem freeMonodromicHom_obj (G : D) (n : ℤ) :
    (freeMonodromicHom P).obj G n = (freeMonodromicHomPiece P n).obj G :=
  rfl

variable {σ A : Type*} [Ring A] [SetLike σ A] [AddSubgroupClass σ A] {𝒜 : ℤ → σ} [GradedRing 𝒜]
  {P} (μ : GradedEndAction 𝒜 P) (G : D)

/-- Degree shift of the action: `a ∈ 𝒜_d` sends `φ : P → G⟨n⟩` to
`μ_d(a) ≫ φ⟨d⟩ ≫ (G⟨n⟩⟨d⟩ ≅ G⟨n + d⟩) : P → G⟨n + d⟩`. -/
theorem freeMonodromicHomSMul_eq {d n : ℤ} (a : 𝒜 d) (φ : ShiftedHom P G n) :
    (freeMonodromicHomSMul μ G rfl a φ : P ⟶ G⟦n + d⟧) =
      μ.hom d a ≫ φ⟦d⟧' ≫ (shiftFunctorAdd' D n d (n + d) rfl).inv.app G :=
  rfl

/-- The unit `1 ∈ 𝒜_0` acts on `V(G)_n` as the identity (`n + 0 = n`). -/
theorem freeMonodromicHomSMul_one {n : ℤ} (φ : ShiftedHom P G n) :
    freeMonodromicHomSMul μ G (add_zero n) ⟨1, SetLike.GradedOne.one_mem⟩ φ = φ := by
  rw [freeMonodromicHomSMul, μ.hom_one, ShiftedHom.mk₀_id_comp]

/-- The action is a right action of the graded ring: `φ · (ab) = (φ · a) · b`, degrees
`n ↦ n + i ↦ n + i + j`. -/
theorem freeMonodromicHomSMul_mul {i j n m : ℤ} (a : 𝒜 i) (b : 𝒜 j) (φ : ShiftedHom P G n)
    (h : n + (i + j) = m) :
    freeMonodromicHomSMul μ G h ⟨a * b, SetLike.GradedMul.mul_mem a.2 b.2⟩ φ =
      freeMonodromicHomSMul μ G ((add_assoc n i j).trans h) b
        (freeMonodromicHomSMul μ G rfl a φ) := by
  rw [freeMonodromicHomSMul, freeMonodromicHomSMul, freeMonodromicHomSMul, μ.hom_mul,
    ShiftedHom.comp_assoc _ _ _ rfl rfl ((add_assoc n i j).trans h)]

end CategoryTheory.Sanity

namespace CoxeterMatrix.Realization.Sanity

section BraidVertex

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type u} [CommRing k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h] (P : M.Realization k h)
  {W : Type*} [Group W] (cs : CoxeterSystem M W)

/-- For `s = r` (`m_ss = 1`) the identity of `B_s` is `f_ss`. -/
theorem isBraidVertex_id (s : B) : P.IsBraidVertex cs s s LinearMap.id :=
  ⟨rfl, fun _ _ hy ↦ hy⟩

/-- `f_rs ∘ f_sr` fixes `1⊗` and has degree 0. -/
theorem isBraidVertex_comp {s r : B} {f g} (hf : P.IsBraidVertex cs s r f)
    (hg : P.IsBraidVertex cs r s g) : (g ∘ₗ f) 1 = 1 ∧
      ∀ i, ∀ y ∈ P.bottSamelsonGrading cs (braidWord M r s).reverse i,
        (g ∘ₗ f) y ∈ P.bottSamelsonGrading cs (braidWord M r s).reverse i := by
  refine ⟨?_, fun i y hy ↦ hg.2 i _ (hf.2 i y hy)⟩
  rw [LinearMap.comp_apply, hf.1, hg.1]

/-- In type `A₂`: the identity of `B_s` is `f_ss`. -/
theorem isBraidVertex_id_A_two :
    CoxeterMatrix.Realization.rankTwo.IsBraidVertex (CoxeterMatrix.A 2).toCoxeterSystem 0 0
      LinearMap.id :=
  isBraidVertex_id _ _ 0

/-- Exclusion: the zero map is not `f_sr` once `1⊗ ≠ 0` in `X_rs`. -/
theorem not_isBraidVertex_zero (s r : B)
    (h1 : (1 : P.BottSamelson cs (braidWord M s r).reverse) ≠ 0) : ¬ P.IsBraidVertex cs s r 0 :=
  fun hf ↦ h1 (by simpa using hf.1.symm)

/-- `f_sr` has degree 0: it maps `X_sr` in degree `i` into `X_rs` in degree `i`. -/
theorem isBraidVertex_map_mem_grading {s r : B} {f} (hf : P.IsBraidVertex cs s r f) {i : ℤ}
    {y : P.BottSamelson cs (braidWord M r s).reverse}
    (hy : y ∈ P.bottSamelsonGrading cs (braidWord M r s).reverse i) :
    f y ∈ P.bottSamelsonGrading cs (braidWord M s r).reverse i :=
  hf.2 i y hy

/-- Exclusion by degree: a map fixing `1⊗` that moves some `y` of degree `i` out of degree `i`
is not `f_sr` (for `m_sr ≥ 3`, `f_sr + g` with `g` killing `B_x` is such a map). -/
theorem not_isBraidVertex_of_not_mem_grading {s r : B} {f} {i : ℤ}
    {y : P.BottSamelson cs (braidWord M r s).reverse}
    (hy : y ∈ P.bottSamelsonGrading cs (braidWord M r s).reverse i)
    (hfy : f y ∉ P.bottSamelsonGrading cs (braidWord M s r).reverse i) :
    ¬ P.IsBraidVertex cs s r f :=
  fun hf ↦ hfy (hf.2 i y hy)

end BraidVertex

section LabeledVertex

open CoxeterMatrix (IsLabeledVertex)

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type u} [CommRing k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h] (P : M.Realization k h)
  {W : Type*} [Group W] (cs : CoxeterSystem M W)

/-- For `s = t` (`m_ss = 1`) the identity of `B_s` is the vertex. -/
theorem isLabeledVertex_id (s : B) : IsLabeledVertex P cs s s LinearMap.id :=
  ⟨rfl, fun _ _ hy ↦ hy⟩

/-- In type `A₂`: the identity of `B_s` is the vertex for `s = t`. -/
theorem isLabeledVertex_id_A_two :
    IsLabeledVertex CoxeterMatrix.Realization.rankTwo (CoxeterMatrix.A 2).toCoxeterSystem 0 0
      LinearMap.id :=
  isLabeledVertex_id _ _ 0

/-- The `(t)`-labelled vertex after the `(s)`-labelled one fixes the 1-tensor and has degree 0. -/
theorem isLabeledVertex_comp {s t : B} {f g} (hf : IsLabeledVertex P cs s t f)
    (hg : IsLabeledVertex P cs t s g) : (g ∘ₗ f) 1 = 1 ∧
      ∀ i, ∀ y ∈ P.bottSamelsonGrading cs (braidWord M s t) i,
        (g ∘ₗ f) y ∈ P.bottSamelsonGrading cs (braidWord M s t) i := by
  refine ⟨?_, fun i y hy ↦ hg.2 i _ (hf.2 i y hy)⟩
  rw [LinearMap.comp_apply, hf.1, hg.1]

/-- Exclusion: the zero map is not a labelled vertex once the 1-tensor of `BS(w(s))` is not 0. -/
theorem not_isLabeledVertex_zero (s t : B)
    (h1 : (1 : P.BottSamelson cs (braidWord M t s)) ≠ 0) : ¬ IsLabeledVertex P cs s t 0 :=
  fun hf ↦ h1 (by simpa using hf.1.symm)

/-- Exclusion: a bimodule map that moves some `y` of degree `i` out of degree `i` is not a
labelled vertex. -/
theorem not_isLabeledVertex_of_not_mem_grading {s t : B} {f} {i : ℤ}
    {y : P.BottSamelson cs (braidWord M s t)}
    (hy : y ∈ P.bottSamelsonGrading cs (braidWord M s t) i)
    (hfy : f y ∉ P.bottSamelsonGrading cs (braidWord M t s) i) : ¬ IsLabeledVertex P cs s t f :=
  fun hf ↦ hfy (hf.2 i y hy)

/-- The conditions on a vertex, for equal pairs of words. -/
theorem vertex_congr {v v' w w' : List B} (hv : v = v') (hw : w = w')
    {f : P.BottSamelson cs v →ₗ[SymmetricAlgebra k (Dual k h) ⊗[k] SymmetricAlgebra k (Dual k h)]
      P.BottSamelson cs w}
    {g : P.BottSamelson cs v' →ₗ[SymmetricAlgebra k (Dual k h) ⊗[k] SymmetricAlgebra k (Dual k h)]
      P.BottSamelson cs w'} (hfg : HEq f g) :
    (f 1 = 1 ∧ ∀ i, ∀ y ∈ P.bottSamelsonGrading cs v i, f y ∈ P.bottSamelsonGrading cs w i) ↔
      (g 1 = 1 ∧ ∀ i, ∀ y ∈ P.bottSamelsonGrading cs v' i,
        g y ∈ P.bottSamelsonGrading cs w' i) := by
  subst hv hw
  rw [eq_of_heq hfg]

/-- An alternating word read backwards. -/
theorem reverse_alternatingWord (m : ℕ) (s t : B) :
    (CoxeterSystem.alternatingWord s t m).reverse = if Even m then
      CoxeterSystem.alternatingWord t s m else CoxeterSystem.alternatingWord s t m := by
  induction m generalizing s t with
  | zero => simp [CoxeterSystem.alternatingWord]
  | succ m ih =>
    conv_lhs => rw [CoxeterSystem.alternatingWord_succ, List.concat_eq_append,
      List.reverse_concat, ih]
    by_cases hm : Even m <;> simp [hm, CoxeterSystem.alternatingWord_succ', Nat.even_add_one]

/-- For odd `m_st` the word ending in `t` begins with `t`: the `(s)`-labelled vertex is
Libedinsky's `f_ts : X_ts → X_st`. -/
theorem isLabeledVertex_iff_isBraidVertex_of_odd {s t : B} (hm : Odd (M s t)) {f g}
    (hfg : HEq f g) : IsLabeledVertex P cs s t f ↔ P.IsBraidVertex cs t s g :=
  vertex_congr P cs
    (by rw [braidWord, reverse_alternatingWord, if_neg (Nat.not_even_iff_odd.2 hm)])
    (by rw [braidWord, M.symmetric t s, reverse_alternatingWord,
      if_neg (Nat.not_even_iff_odd.2 hm)]) hfg

/-- For even `m_st` the word ending in `t` begins with `s`: the `(s)`-labelled vertex is
Libedinsky's `f_st : X_st → X_ts`. -/
theorem isLabeledVertex_iff_isBraidVertex_of_even {s t : B} (hm : Even (M s t)) {f g}
    (hfg : HEq f g) : IsLabeledVertex P cs s t f ↔ P.IsBraidVertex cs s t g :=
  vertex_congr P cs
    (by rw [braidWord, braidWord, M.symmetric t s, reverse_alternatingWord, if_pos hm])
    (by rw [braidWord, braidWord, M.symmetric t s, reverse_alternatingWord, if_pos hm]) hfg

/-- The 6-valent vertex of type `A₂` exists, for both labels. -/
theorem exists_isLabeledVertex_A_two {s t : Fin 2} (hst : s ≠ t) :
    ∃ f, IsLabeledVertex rankTwo (CoxeterMatrix.A 2).toCoxeterSystem s t f :=
  ComplementaryLemmas.exists_sixValent _ hst

/-- The 6-valent vertex of type `A₂` is unique. -/
theorem isLabeledVertex_unique_A_two {s t : Fin 2} (hst : s ≠ t) {f g}
    (hf : IsLabeledVertex rankTwo (CoxeterMatrix.A 2).toCoxeterSystem s t f)
    (hg : IsLabeledVertex rankTwo (CoxeterMatrix.A 2).toCoxeterSystem s t g) : f = g :=
  ComplementaryLemmas.sixValent_unique _ hst (hf.1.trans hg.1.symm) hf.2 hg.2

/-- Exclusion: for `s = t` twice the identity of `B_s` is no vertex: it has degree 0, but it doubles
the 1-tensor. -/
theorem not_isLabeledVertex_id_add_id :
    ¬ IsLabeledVertex rankTwo (CoxeterMatrix.A 2).toCoxeterSystem 0 0
      (LinearMap.id + LinearMap.id) := by
  rintro ⟨h, -⟩
  obtain ⟨φ, -⟩ := rankTwo.exists_bottSamelson_ringHom (CoxeterMatrix.A 2).toCoxeterSystem
    (w := braidWord (CoxeterMatrix.A 2) 0 0)
    (fun _ ↦ RingHom.id (SymmetricAlgebra ℚ (Dual ℚ (Fin 3 → ℚ)))) (fun _ _ ↦ rfl) fun _ _ _ ↦ rfl
  exact one_ne_zero ((map_one φ).symm.trans ((congrArg φ (add_eq_left.mp h)).trans (map_zero φ)))

end LabeledVertex

section Character

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type u} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] (P : M.Realization k h) {W : Type*} [Group W]
  (cs : CoxeterSystem M W) (G : GradedBimodule.{u, u} (SymmetricAlgebra.evenGrading k (Dual k h)))

local notation "𝓟" => CoxeterMatrix.HeckeParameters.lusztig (M := M) (fun _ ↦ -1) fun _ _ _ ↦ rfl

/-- `H_1 = 1`. -/
theorem iwahoriHeckeStandard_one_soergel : cs.iwahoriHeckeStandard 𝓟 1 = 1 := by
  unfold CoxeterSystem.iwahoriHeckeStandard CoxeterSystem.iwahoriHeckeWord
  obtain ⟨hr, he⟩ := Classical.choose_spec (cs.exists_isReduced 1)
  rw [CategoryTheory.Soergel.Sanity.eq_nil_of_wordProd_eq_one cs hr he.symm]
  simp

/-- `ch^Δ(G) = H_1 = 1` when `h^Δ(G) = δ_{x,1}` (e.g. `G = R`). -/
theorem standardCharacter_eq_one (h1 : P.standardFiltrationPoly cs G 1 = 1)
    (h0 : ∀ x ≠ 1, P.standardFiltrationPoly cs G x = 0) : P.standardCharacter cs G = 1 := by
  rw [CoxeterMatrix.Realization.standardCharacter,
    finsum_eq_single _ 1 fun x hx ↦ by simp [h0 x hx]]
  simp [h1, iwahoriHeckeStandard_one_soergel]

/-- `ch^Δ(G) = 0` when every `h^Δ_x(G) = 0`. -/
theorem standardCharacter_eq_zero (h0 : ∀ x, P.standardFiltrationPoly cs G x = 0) :
    P.standardCharacter cs G = 0 := by
  simp [CoxeterMatrix.Realization.standardCharacter, h0]

/-- `ch^∇(G) = H_1 = 1` when `h^∇(G) = δ_{x,1}`. -/
theorem costandardCharacter_eq_one (h1 : P.costandardFiltrationPoly cs G 1 = 1)
    (h0 : ∀ x ≠ 1, P.costandardFiltrationPoly cs G x = 0) : P.costandardCharacter cs G = 1 := by
  rw [CoxeterMatrix.Realization.costandardCharacter,
    finsum_eq_single _ 1 fun x hx ↦ by simp [h0 x hx]]
  simp [h1, iwahoriHeckeStandard_one_soergel]

/-- `ch^∇(G) = 0` when every `h^∇_x(G) = 0`. -/
theorem costandardCharacter_eq_zero (h0 : ∀ x, P.costandardFiltrationPoly cs G x = 0) :
    P.costandardCharacter cs G = 0 := by
  simp [CoxeterMatrix.Realization.costandardCharacter, h0]

/-- `ch(G) = 1` when `h^Δ(G) = δ_{x,1}` (`ch` is the `Δ`-character). -/
theorem character_eq_one (h1 : P.standardFiltrationPoly cs G 1 = 1)
    (h0 : ∀ x ≠ 1, P.standardFiltrationPoly cs G x = 0) : P.character cs G = 1 :=
  standardCharacter_eq_one P cs G h1 h0

/-- `ch(G) = 0` when every `h^Δ_x(G) = 0` (`ch` is the `Δ`-character). -/
theorem character_eq_zero (h0 : ∀ x, P.standardFiltrationPoly cs G x = 0) :
    P.character cs G = 0 :=
  standardCharacter_eq_zero P cs G h0

/-- `H_s δ_1 = δ_s`. -/
theorem iwahoriHeckeStandard_simple_soergel_apply (s : B) :
    ((cs.iwahoriHeckeStandard 𝓟 (cs.simple s) : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹]))
      (Finsupp.single 1 1)) = Finsupp.single (cs.simple s) 1 := by
  unfold CoxeterSystem.iwahoriHeckeStandard CoxeterSystem.iwahoriHeckeWord
  obtain ⟨hr, he⟩ := Classical.choose_spec (cs.exists_isReduced (cs.simple s))
  set ω := Classical.choose (cs.exists_isReduced (cs.simple s))
  have hl : ω.length = 1 := by
    have := hr.eq
    rw [← he, cs.length_simple] at this
    exact this.symm
  obtain ⟨i, hi⟩ := List.length_eq_one_iff.mp hl
  rw [hi] at he ⊢
  have he' : cs.simple i = cs.simple s := by simpa using he.symm
  simp [← he']
  simp [CoxeterSystem.iwahoriHeckeGenerator, CoxeterSystem.iwahoriHeckeOperator,
    cs.not_isLeftDescent_one]

/-- `g_{z,x} = 0` unless `z ≤ x`. -/
theorem inverseKLPolynomial_eq_zero {z x : W} (h : ¬ cs.BruhatLE z x) :
    cs.inverseKLPolynomial z x = 0 := by
  rw [CoxeterSystem.inverseKLPolynomial,
    CoxeterSystem.KLBasisSanity.chainSum_eq_zero_of_not_le cs _ _ h, map_zero]

/-- `z ≤ 1` only for `z = 1`. -/
theorem eq_one_of_bruhatLE_one {z : W} (h : cs.BruhatLE z 1) : z = 1 := by
  have hz : z ∈ {x | cs.BruhatLE x (1 : W)} := h
  rwa [CoxeterSystem.KLBasisSanity.lowerSet_one] at hz

/-- `G` with `h^Δ(G) = δ_{x,1}` (e.g. `R`, `ch = b_1 = 1`) is perverse. -/
theorem isPerverse_of_eq_one (h1 : P.standardFiltrationPoly cs G 1 = 1)
    (h0 : ∀ x ≠ 1, P.standardFiltrationPoly cs G x = 0) : P.IsPerverse cs G := by
  intro z
  rw [character_eq_one P cs G h1 h0]
  have h1' : (((1 : cs.iwahoriHeckeAlgebra 𝓟) : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹]))
      (Finsupp.single 1 1)) = Finsupp.single 1 1 := rfl
  rw [h1', Finsupp.sum_single_index (by simp), mul_one]
  by_cases hz : z = 1
  · exact ⟨1, by rw [hz, CoxeterSystem.KLBasisSanity.inverseKLPolynomial_self, Nat.cast_one]⟩
  · exact ⟨0, by
      rw [inverseKLPolynomial_eq_zero cs fun h ↦ hz (eq_one_of_bruhatLE_one cs h), Nat.cast_zero]⟩

/-- `G` with `h^Δ(G) = v δ_{x,1}` (e.g. `R(1)`, `ch = v b_1`) is not perverse. -/
theorem not_isPerverse_of_eq_T (h1 : P.standardFiltrationPoly cs G 1 = T 1)
    (h0 : ∀ x ≠ 1, P.standardFiltrationPoly cs G x = 0) : ¬ P.IsPerverse cs G := by
  intro hP
  obtain ⟨n, hn⟩ := hP 1
  have hm : AddMonoidAlgebra.mapRingHom ℤ (Nat.castRingHom ℤ) (T 1 : ℕ[T;T⁻¹]) = T 1 := by
    show AddMonoidAlgebra.mapRingHom ℤ (Nat.castRingHom ℤ) (AddMonoidAlgebra.single 1 1) =
      AddMonoidAlgebra.single 1 1
    rw [AddMonoidAlgebra.mapRingHom_single, map_one]
  have hc : P.character cs G = (T 1 : ℤ[T;T⁻¹]) • 1 := by
    rw [CoxeterMatrix.Realization.character, CoxeterMatrix.Realization.standardCharacter,
      finsum_eq_single _ 1 fun x hx ↦ by simp [h0 x hx], h1, hm, iwahoriHeckeStandard_one_soergel]
  have hv : ((((T 1 : ℤ[T;T⁻¹]) • 1 : cs.iwahoriHeckeAlgebra 𝓟) :
      Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) (Finsupp.single 1 1)) = Finsupp.single 1 (T 1) := by
    simp [Finsupp.smul_single]
  rw [hc, hv, Finsupp.sum_single_index (by simp),
    CoxeterSystem.KLBasisSanity.inverseKLPolynomial_self, one_mul] at hn
  have h2 : (T (-1) : ℤ[T;T⁻¹]) = T 1 := by rw [← invert_T, hn, map_natCast]
  have := congrArg LaurentPolynomial.degree h2
  simp [degree_T] at this

/-- `ch(G) δ_1 = v δ_1 + δ_s` for `B_s`-type multiplicities (`h^Δ_1 = v`, `h^Δ_s = 1`,
`ch = H_s + v`). -/
theorem character_apply_of_Bs (s : B) (h1 : P.standardFiltrationPoly cs G 1 = T 1)
    (hs : P.standardFiltrationPoly cs G (cs.simple s) = 1)
    (h0 : ∀ x, x ≠ 1 → x ≠ cs.simple s → P.standardFiltrationPoly cs G x = 0) :
    ((P.character cs G : cs.iwahoriHeckeAlgebra 𝓟) : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹]))
      (Finsupp.single 1 1) = Finsupp.single 1 (T 1) + Finsupp.single (cs.simple s) 1 := by
  classical
  have hne : cs.simple s ≠ 1 := CoxeterSystem.KLBasisSanity.simple_ne_one cs s
  have hm : AddMonoidAlgebra.mapRingHom ℤ (Nat.castRingHom ℤ) (T 1 : ℕ[T;T⁻¹]) = T 1 := by
    show AddMonoidAlgebra.mapRingHom ℤ (Nat.castRingHom ℤ) (AddMonoidAlgebra.single 1 1) =
      AddMonoidAlgebra.single 1 1
    rw [AddMonoidAlgebra.mapRingHom_single, map_one]
  have hc : P.character cs G =
      (T 1 : ℤ[T;T⁻¹]) • 1 + cs.iwahoriHeckeStandard 𝓟 (cs.simple s) := by
    rw [CoxeterMatrix.Realization.character, CoxeterMatrix.Realization.standardCharacter,
      finsum_eq_sum_of_support_subset (s := {1, cs.simple s}) _ (fun x hx ↦ by
        by_contra hx'
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff, not_or] at hx'
        exact hx (by simp [h0 x hx'.1 hx'.2])),
      Finset.sum_pair hne.symm, h1, hs, hm, map_one, one_smul, iwahoriHeckeStandard_one_soergel]
  rw [hc]
  simp [iwahoriHeckeStandard_simple_soergel_apply, Finsupp.smul_single]

/-- `B_s`-type multiplicities (`ch = H_s + v = b_s`) are perverse: their Kazhdan–Lusztig
coordinates are `δ_{z,s}`. -/
theorem isPerverse_of_Bs (s : B) (h1 : P.standardFiltrationPoly cs G 1 = T 1)
    (hs : P.standardFiltrationPoly cs G (cs.simple s) = 1)
    (h0 : ∀ x, x ≠ 1 → x ≠ cs.simple s → P.standardFiltrationPoly cs G x = 0) :
    P.IsPerverse cs G := by
  intro z
  rw [character_apply_of_Bs P cs G s h1 hs h0,
    Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ mul_add _ _ _),
    Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), mul_one]
  by_cases hz1 : z = 1
  · subst hz1
    refine ⟨0, ?_⟩
    rw [CoxeterSystem.KLBasisSanity.inverseKLPolynomial_self,
      CoxeterSystem.KLBasisSanity.inverseKLPolynomial_one_simple, one_mul, Nat.cast_zero,
      add_neg_cancel]
  · rw [inverseKLPolynomial_eq_zero cs fun h ↦ hz1 (eq_one_of_bruhatLE_one cs h), zero_mul,
      zero_add]
    by_cases hzs : z = cs.simple s
    · exact ⟨1, by rw [hzs, CoxeterSystem.KLBasisSanity.inverseKLPolynomial_self, Nat.cast_one]⟩
    · refine ⟨0, ?_⟩
      have hle : ¬ cs.BruhatLE z (cs.simple s) := fun h ↦ by
        have hz : z ∈ {x | cs.BruhatLE x (cs.simple s)} := h
        rw [CoxeterSystem.KLBasisSanity.lowerSet_simple] at hz
        rcases hz with hz | hz
        · exact hz1 hz
        · exact hzs hz
      rw [inverseKLPolynomial_eq_zero cs hle, Nat.cast_zero]

end Character

namespace Diagrammatic

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type u} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] {P : M.Realization k h} {W : Type*}
  [Group W] {cs : CoxeterSystem M W} (D : P.DiagrammaticHeckeModel cs)

/-- `I_∅ = 0`. -/
theorem lowerTermsIdeal_nil (x : List B) : D.lowerTermsIdeal x [] = ⊥ := by
  rw [DiagrammaticHeckeModel.lowerTermsIdeal, AddSubgroup.closure_eq_bot_iff]
  rintro φ ⟨a, b, s, hw, -⟩
  simp at hw

/-- The top boundary dot for `a = b = ∅` is the start dot `R → B_s` (`B_∅ = 𝟙`, `B_s = B_s ⊗ 𝟙`). -/
theorem topDot_nil_nil (s : B) :
    D.topDot [] [] s = D.gens.startDot s ≫ (ρ_ (D.gens.obj s)).inv := by
  simp [DiagrammaticHeckeModel.topDot, DiagrammaticHeckeModel.wordAppend]
  monoidal

/-- The top boundary dot `R → B_s` is a lower term for `w = s`. -/
theorem topDot_mem_lowerTermsIdeal (s : B) : D.topDot [] [] s ∈ D.lowerTermsIdeal [] [s] :=
  AddSubgroup.subset_closure ⟨[], [], s, rfl, 𝟙 _, by simp⟩

end Diagrammatic

end CoxeterMatrix.Realization.Sanity

namespace ModuleCat.Sanity

variable {A : Type u} [CommRing A]

/-- Base change along the identity `A → A` is exact: `A` is Tor-independent of every module. -/
theorem isTorIndependent_self (N : ModuleCat.{u} A) : N.IsTorIndependent (ModuleCat.of A A) := by
  have : Projective (ModuleCat.of A A) :=
    ModuleCat.projective_of_free (Module.Basis.singleton Unit A)
  intro n
  exact isZero_Tor_succ_of_projective _ _ _ n

/-- Free modules are Tor-independent of every module. -/
theorem isTorIndependent_of_basis {ι : Type u} (N F : ModuleCat.{u} A) (b : Module.Basis ι A F) :
    N.IsTorIndependent F := by
  have := ModuleCat.projective_of_free b
  intro n
  exact isZero_Tor_succ_of_projective _ _ _ n

section TorZModTwo

open HomologicalComplex

/-- `2 : ℤ → ℤ`. -/
noncomputable abbrev mulTwo : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ :=
  ModuleCat.ofHom (2 • LinearMap.id)

/-- `ℤ → ℤ/2`. -/
noncomputable abbrev castTwo : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ (ZMod 2) :=
  ModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap

/-- The relation `1 → 0` of `ComplexShape.down ℕ`. -/
theorem rel_one_zero : (ComplexShape.down ℕ).Rel 1 0 := rfl

/-- The complex `0 → ℤ --2--> ℤ → 0` in degrees `1`, `0`. -/
noncomputable abbrev twoComplex : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  double mulTwo rel_one_zero

/-- `d₁ = 2`. -/
theorem twoComplex_d : twoComplex.d 1 0 =
    (doubleXIso₀ _ _).hom ≫ mulTwo ≫ (doubleXIso₁ _ rel_one_zero one_ne_zero).inv :=
  double_d _ _ _

/-- The augmentation `ℤ → ℤ/2`. -/
noncomputable def twoπ :
    twoComplex ⟶ (ChainComplex.single₀ _).obj (ModuleCat.of ℤ (ZMod 2)) :=
  (twoComplex.toSingle₀Equiv _).symm
    ⟨(doubleXIso₁ _ rel_one_zero one_ne_zero).hom ≫ castTwo, by
      rw [twoComplex_d]
      ext x
      simp
      rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]⟩

/-- `ℤ` is a projective `ℤ`-module. -/
theorem projective_int : Projective (ModuleCat.of ℤ ℤ) :=
  ModuleCat.projective_of_free (Module.Basis.singleton Unit ℤ)

/-- `0 → ℤ --2--> ℤ → ℤ/2 → 0` is a projective resolution. -/
noncomputable def twoResolution : ProjectiveResolution (ModuleCat.of ℤ (ZMod 2)) where
  complex := twoComplex
  projective n := by
    rcases n with _ | _ | n
    · exact Projective.of_iso (doubleXIso₁ _ rel_one_zero one_ne_zero).symm projective_int
    · exact Projective.of_iso (doubleXIso₀ _ rel_one_zero).symm projective_int
    · exact Projective.of_iso (isZero_double_X _ _ _ (by omega) (by omega)).isoZero.symm
        inferInstance
  π := twoπ
  quasiIso := ⟨fun m ↦ by
    rcases m with _ | m
    · rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _
        (by simp; rfl) (by simp; rfl) (by simp; rfl)]
      have hπ : twoπ.f 0 = (doubleXIso₁ mulTwo rel_one_zero one_ne_zero).hom ≫ castTwo := rfl
      constructor
      · have hz : mulTwo ≫ castTwo = 0 := by
          ext
          simp
          exact rfl
        refine (ShortComplex.exact_iff_of_iso (S₂ := ShortComplex.mk mulTwo castTwo hz) ?_).mpr ?_
        · exact ShortComplex.isoMk (doubleXIso₀ mulTwo rel_one_zero)
            (doubleXIso₁ mulTwo rel_one_zero one_ne_zero) (Iso.refl _)
            (by
              change _ ≫ mulTwo = twoComplex.d 1 0 ≫ _
              rw [twoComplex_d, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id])
            (by change _ = twoπ.f 0 ≫ 𝟙 _; rw [hπ]; exact (Category.comp_id _).symm)
        · rw [ShortComplex.moduleCat_exact_iff]
          intro y hy
          obtain ⟨z, hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hy
          exact ⟨z, by simp [hz]⟩
      · change Epi (twoπ.f 0)
        rw [hπ]
        have : Epi castTwo := by
          rw [ModuleCat.epi_iff_surjective]
          intro r
          obtain ⟨y, hy⟩ := ZMod.intCast_surjective (show ZMod 2 from r)
          exact ⟨y, hy⟩
        exact @epi_comp _ _ _ _ _ _ inferInstance _ this
    · rw [quasiIsoAt_iff_exactAt' (hL := ChainComplex.exactAt_succ_single_obj ..),
        HomologicalComplex.exactAt_iff' _ (m + 2) (m + 1) m (by simp) (by simp)]
      rcases m with _ | m
      · rw [ShortComplex.exact_iff_mono _ ((isZero_double_X mulTwo rel_one_zero 2 (by omega)
          (by omega)).eq_of_src _ _)]
        change Mono (twoComplex.d 1 0)
        rw [twoComplex_d]
        have : Mono mulTwo := by
          rw [ModuleCat.mono_iff_injective]
          intro a b h
          simpa using h
        infer_instance
      · exact ShortComplex.exact_of_isZero_X₂ _
          (isZero_double_X mulTwo rel_one_zero _ (by omega) (by omega))⟩

/-- `1 ⊗ (n + n) = (1 + 1) ⊗ n = 0` in `ℤ/2 ⊗ N`. -/
theorem one_tmul_add_self {N : Type} [AddCommGroup N] [Module ℤ N] (n : N) :
    (1 : ZMod 2) ⊗ₜ[ℤ] (n + n) = 0 := by
  rw [TensorProduct.tmul_add, ← TensorProduct.add_tmul, show (1 + 1 : ZMod 2) = 0 from rfl,
    TensorProduct.zero_tmul]

/-- `1 ⊗ y ≠ 0` in `ℤ/2 ⊗ N` for `y` a generator of `N ≅ ℤ`. -/
theorem one_tmul_ne_zero {N : Type} [AddCommGroup N] [Module ℤ N] (e : N ≃ₗ[ℤ] ℤ) {y : N}
    (hy : e y = 1) : (1 : ZMod 2) ⊗ₜ[ℤ] y ≠ 0 := by
  intro h
  have h' := congrArg (fun t ↦ TensorProduct.rid ℤ (ZMod 2) (e.toLinearMap.lTensor (ZMod 2) t)) h
  simp [hy] at h'

/-- Non-instance: `ℤ/2` is not Tor-independent of itself over `ℤ`: `Tor^ℤ_1(ℤ/2, ℤ/2) = ℤ/2 ≠ 0`,
computed from the resolution `0 → ℤ --2--> ℤ → ℤ/2 → 0` (`1 ⊗ 1` is a nonzero cycle in degree
`1` of `ℤ/2 ⊗ (ℤ --2--> ℤ)`). -/
theorem not_isTorIndependent_zmod_two :
    ¬ (ModuleCat.of ℤ (ZMod 2)).IsTorIndependent (ModuleCat.of ℤ (ZMod 2)) := by
  intro h
  have h2 := (h 0).of_iso (twoResolution.isoLeftDerivedObj
    ((tensoringLeft _).obj (ModuleCat.of ℤ (ZMod 2))) 1).symm
  rw [HomologicalComplex.homologyFunctor_obj, ← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ 2 1 0 (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff] at h2
  have hd : twoComplex.d 2 1 = 0 := double_d_eq_zero₀ _ _ _ _ (by omega)
  obtain ⟨x₁, hx₁⟩ := h2 ((1 : ZMod 2) ⊗ₜ[ℤ] (doubleXIso₀ mulTwo rel_one_zero).inv (1 : ℤ)) (by
    change (ModuleCat.of ℤ (ZMod 2) ◁ twoComplex.d 1 0) _ = 0
    rw [twoComplex_d]
    change (1 : ZMod 2) ⊗ₜ[ℤ] (doubleXIso₁ mulTwo rel_one_zero one_ne_zero).inv
      (mulTwo ((doubleXIso₀ mulTwo rel_one_zero).hom ((doubleXIso₀ mulTwo rel_one_zero).inv 1))) = 0
    rw [Iso.inv_hom_id_apply]
    change (1 : ZMod 2) ⊗ₜ[ℤ] (doubleXIso₁ mulTwo rel_one_zero one_ne_zero).inv ((1 : ℤ) + 1) = 0
    rw [map_add]
    exact one_tmul_add_self _)
  change (ModuleCat.of ℤ (ZMod 2) ◁ twoComplex.d 2 1) x₁ = _ at hx₁
  rw [hd, MonoidalPreadditive.whiskerLeft_zero] at hx₁
  exact one_tmul_ne_zero (doubleXIso₀ mulTwo rel_one_zero).toLinearEquiv
    (by exact Iso.inv_hom_id_apply (doubleXIso₀ mulTwo rel_one_zero) (1 : ℤ)) (hx₁.symm.trans rfl)

end TorZModTwo

end ModuleCat.Sanity

namespace AlcoveHeckeSanity

variable {S Ω : Type*} (up : S → Ω → Ω) (lt : Ω → Ω → Prop)

/-- `T_s e(λ) = e(λ_s)` when `λ < λ_s` (e.g. `λ = λ₀` in the lowest alcove). -/
theorem alcoveHeckeOperator_single_of_lt {s : S} {a : Ω} (h : lt a (up s a)) :
    alcoveHeckeOperator up lt s (Finsupp.single a 1) = Finsupp.single (up s a) 1 := by
  simp [alcoveHeckeOperator, h]

/-- The quadratic relation `(T_s − t²)(T_s + 1) = 0` on `𝔐`, for `λ ↦ λ_s` an involution with
exactly one of `λ < λ_s`, `λ_s < λ`. -/
theorem alcoveHeckeOperator_quadratic {s : S} (hinv : ∀ a, up s (up s a) = a)
    (htot : ∀ a, lt a (up s a) ↔ ¬ lt (up s a) a) :
    (alcoveHeckeOperator up lt s - (T 2 : ℤ[T;T⁻¹]) • 1) * (alcoveHeckeOperator up lt s + 1) =
      0 := by
  refine Finsupp.lhom_ext' fun a ↦ LinearMap.ext_ring ?_
  by_cases h : lt a (up s a)
  · have h' : ¬ lt (up s a) a := (htot a).1 h
    simp [alcoveHeckeOperator, h, h', hinv]
    module
  · have h' : lt (up s a) a := by
      by_contra h''
      exact h ((htot a).2 h'')
    simp [alcoveHeckeOperator, h, h', hinv]
    module

end AlcoveHeckeSanity

namespace AJSObject.Sanity

variable {Γ Φ S : Type*} [CommRing S] {Sβ : Φ → Subsemiring S} {up : Φ → Γ → Γ}

/-- If `β↑c = c`, `M(c, β)` lies in `M(c)`: second coordinates vanish. -/
theorem snd_eq_zero_of_fixed (X : AJSObject.{v} Γ Φ S Sβ up) {c : Γ} {β : Φ} (hc : up β c = c)
    {p : X.obj c × X.obj (up β c)} (hp : p ∈ X.sub c β) : p.2 = 0 := by
  obtain ⟨a, rfl⟩ := X.fixed_le c β hc hp
  simp

/-- Without fixed points (`β↑c ≠ c`), `M(c, β) = M(c) ⊕ M(β↑c)` is allowed. -/
theorem exists_sub_top (hup : ∀ β c, up β c ≠ c) (F : Γ → ModuleCat.{v} S)
    (hF : {c | Nontrivial (F c)}.Finite) :
    ∃ X : AJSObject.{v} Γ Φ S Sβ up, ∀ c β, X.obj c = F c ∧ X.sub c β = ⊤ :=
  ⟨⟨F, fun _ _ ↦ ⊤, hF, fun c β h ↦ (hup β c h).elim⟩, fun _ _ ↦ ⟨rfl, rfl⟩⟩

section RankOne

open Polynomial

/-- `A^α = ℚ[α^∨] ⊆ A^∅ = ℚ[α^∨, (α^∨)⁻¹]`. -/
noncomputable abbrev rootSubring : Subsemiring ℚ[T;T⁻¹] := (Polynomial.toLaurent (R := ℚ)).rangeS

/-- The support of `M`: `M(λ) = A^∅` for `λ ∈ {0, 1}`, else `0`. -/
noncomputable def supp (c : ℤ) : Submodule ℚ[T;T⁻¹] ℚ[T;T⁻¹] :=
  if c = 0 ∨ c = 1 then ⊤ else ⊥

/-- The modules `M(λ)`. -/
noncomputable abbrev objP1 (c : ℤ) : ModuleCat.{0} ℚ[T;T⁻¹] := ModuleCat.of _ (supp c)

/-- `M(λ, α) = {(f, g) | f, g ∈ A^α, f ≡ g mod α^∨}`. -/
noncomputable def subP1 (c : ℤ) : Submodule rootSubring (objP1 c × objP1 (c + 1)) where
  carrier := {p | ∃ a b : ℚ[X], toLaurent a = p.1.val ∧ toLaurent b = p.2.val ∧ X ∣ a - b}
  add_mem' := by
    rintro p q ⟨a, b, ha, hb, hab⟩ ⟨a', b', ha', hb', hab'⟩
    refine ⟨a + a', b + b', by simp [ha, ha'], by simp [hb, hb'], ?_⟩
    rw [add_sub_add_comm]
    exact dvd_add hab hab'
  zero_mem' := ⟨0, 0, by simp, by simp, by simp⟩
  smul_mem' := by
    rintro ⟨_, q, rfl⟩ p ⟨a, b, ha, hb, hab⟩
    refine ⟨q * a, q * b, ?_, ?_, ?_⟩
    · change toLaurent (q * a) = toLaurent q * p.1.val
      rw [map_mul, ha]
    · change toLaurent (q * b) = toLaurent q * p.2.val
      rw [map_mul, hb]
    · rw [← mul_sub]
      exact dvd_mul_of_dvd_right hab q

/-- The rank-one object `M` of `K(Ω)`. -/
noncomputable def ajsP1 :
    AJSObject.{0} ℤ Unit ℚ[T;T⁻¹] (fun _ ↦ rootSubring) (fun _ c ↦ c + 1) where
  obj := objP1
  sub c _ := subP1 c
  finite := (Set.toFinite ({0, 1} : Set ℤ)).subset fun c hc ↦ by
    by_contra h
    have h' : ¬ (c = 0 ∨ c = 1) := by simpa using h
    have hs : supp c = ⊥ := if_neg h'
    have hc' : Nontrivial (supp c) := hc
    rw [hs] at hc'
    exact not_nontrivial _ hc'
  fixed_le c _ h := absurd h (by omega)

/-- `M(0) = A^∅`. -/
theorem supp_zero : supp 0 = ⊤ := if_pos (Or.inl rfl)

/-- `M(1) = A^∅`. -/
theorem supp_one : supp 1 = ⊤ := if_pos (Or.inr rfl)

/-- `1 ∈ M(0)`. -/
noncomputable def oneZero : supp 0 := ⟨1, by rw [supp_zero]; trivial⟩

/-- `1 ∈ M(1)`. -/
noncomputable def oneOne : supp 1 := ⟨1, by rw [supp_one]; trivial⟩

/-- `(1, 1) ∈ M(0, α)`: the diagonal lies in `M(0, α)`. -/
theorem one_one_mem_ajsP1_sub :
    ((oneZero, oneOne) : ajsP1.obj 0 × ajsP1.obj (0 + 1)) ∈ ajsP1.sub 0 () :=
  ⟨1, 1, by simp [oneZero], by simp [oneOne], by simp⟩

/-- `(1, 0) ∉ M(0, α)`: `M(0, α)` is a proper congruence submodule. -/
theorem one_zero_not_mem_ajsP1_sub :
    ((oneZero, 0) : ajsP1.obj 0 × ajsP1.obj (0 + 1)) ∉ ajsP1.sub 0 () := by
  rintro ⟨a, b, ha, hb, hab⟩
  have ha' : a = 1 := Polynomial.toLaurent_injective (by rw [ha]; simp [oneZero])
  have hb' : b = 0 := Polynomial.toLaurent_injective (by rw [hb, map_zero]; rfl)
  subst ha' hb'
  simp [Polynomial.X_dvd_iff] at hab

/-- Non-instance: in the rank-one object `M` (`ajsP1`), no morphism `M → M` is the identity on
`M(0)` and zero on `M(1)`: it would send `(1, 1) ∈ M(0, α)` to `(1, 0) ∉ M(0, α)`. -/
theorem not_exists_hom_id_zero_ajsP1 :
    ¬ ∃ f : AJSObject.Hom ajsP1 ajsP1, f.app 0 = 𝟙 _ ∧ f.app 1 = 0 := by
  rintro ⟨f, h0, h1⟩
  have h1' : f.app (0 + 1) = 0 := h1
  have hf := f.map_sub 0 () _ one_one_mem_ajsP1_sub
  simp only [h0, h1', ModuleCat.hom_id, ModuleCat.hom_zero] at hf
  exact one_zero_not_mem_ajsP1_sub hf

end RankOne

variable (X : AJSObject.{v} Γ Φ S Sβ up)

/-- The zero subobject. -/
def zeroSub : X.Subobject :=
  ⟨fun _ ↦ ⊥, fun _ _ ↦ ⊥, fun _ _ ↦ bot_le, fun _ _ p hp ↦ by
    rw [Submodule.mem_bot] at hp
    subst hp
    exact ⟨zero_mem _, zero_mem _⟩⟩

/-- `M` as a subobject of itself. -/
def topSub : X.Subobject :=
  ⟨fun _ ↦ ⊤, X.sub, fun _ _ ↦ le_rfl, fun _ _ _ _ ↦ ⟨Submodule.mem_top, Submodule.mem_top⟩⟩

/-- The zero subobject is compatible. -/
theorem zeroSub_isCompatible : (zeroSub X).IsCompatible := by
  intro c β p
  simp only [zeroSub, Submodule.mem_bot]
  constructor
  · rintro rfl
    exact ⟨zero_mem _, rfl, rfl⟩
  · rintro ⟨-, h1, h2⟩
    exact Prod.ext h1 h2

/-- `M` itself is a compatible subobject. -/
theorem topSub_isCompatible : (topSub X).IsCompatible := fun c β p ↦ by
  simp [topSub]

/-- `N(λ) = M(λ)`, `N(λ, β) = 0`: a subobject, in general not compatible. -/
def topBotSub : X.Subobject :=
  ⟨fun _ ↦ ⊤, fun _ _ ↦ ⊥, fun _ _ ↦ bot_le, fun _ _ _ _ ↦ ⟨Submodule.mem_top, Submodule.mem_top⟩⟩

/-- Non-instance: `N(λ) = M(λ)`, `N(λ, β) = 0` is compatible only when every `M(λ, β)` is `0`. -/
theorem topBotSub_isCompatible_iff : (topBotSub X).IsCompatible ↔ ∀ c β, X.sub c β = ⊥ := by
  constructor
  · intro h c β
    rw [Submodule.eq_bot_iff]
    intro p hp
    exact (Submodule.mem_bot _).mp (((h c β p).2 ⟨hp, Submodule.mem_top, Submodule.mem_top⟩))
  · intro h c β p
    simp [topBotSub, h c β]

/-- Non-instance: in the rank-one object `ajsP1`, `N(λ) = M(λ)`, `N(λ, β) = 0` is not compatible
(`(1, 1) ∈ M(0, α)` is missing from `N(0, α)`). -/
theorem not_isCompatible_topBotSub_ajsP1 : ¬ (topBotSub ajsP1).IsCompatible := fun h ↦ by
  have h0 := (topBotSub_isCompatible_iff ajsP1).mp h 0 ()
  have hm := one_one_mem_ajsP1_sub
  rw [h0, Submodule.mem_bot] at hm
  have h1 : (oneZero : supp 0).val = 0 := congrArg (fun p ↦ p.1.val) hm
  exact one_ne_zero h1

/-- The image of `M(λ, β)` lies in `(M/N)(λ, β)`. -/
theorem mk_mem_quotient_sub (N : X.Subobject) {c : Γ} {β : Φ} {p : X.obj c × X.obj (up β c)}
    (hp : p ∈ X.sub c β) :
    ((N.obj c).mkQ p.1, (N.obj (up β c)).mkQ p.2) ∈ N.quotient.sub c β :=
  ⟨p, hp, rfl⟩

/-- `M/0 ≅ M` (the quotient maps by `0` are isomorphisms, carrying `M(λ, β)` onto
itself). -/
theorem nonempty_quotient_zeroSub_iso : Nonempty ((zeroSub X).quotient ≅ X) := by
  refine ⟨⟨⟨fun c ↦ ModuleCat.ofHom (Submodule.quotEquivOfEqBot _ rfl).toLinearMap, ?_⟩,
    ⟨fun c ↦ ModuleCat.ofHom ((zeroSub X).obj c).mkQ, fun c β p hp ↦ ⟨p, hp, rfl⟩⟩, ?_, ?_⟩⟩
  · rintro c β _ ⟨p, hp, rfl⟩
    exact hp
  · apply AJSObject.Hom.ext
    funext c
    ext x
    induction x using Submodule.Quotient.induction_on
    rfl
  · apply AJSObject.Hom.ext
    funext c
    ext x
    rfl

/-- `M/M = 0`. -/
theorem subsingleton_quotient_topSub (c : Γ) : Subsingleton ((topSub X).quotient.obj c) :=
  inferInstanceAs (Subsingleton (X.obj c ⧸ (⊤ : Submodule S (X.obj c))))

end AJSObject.Sanity

namespace ComplementaryLemmas.SoergelCharacter

open CoxeterMatrix CoxeterMatrix.Realization ComplementaryLemmas.StandardFiltration

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type u} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] (P : M.Realization k h) {W : Type*} [Group W]
  (cs : CoxeterSystem M W) (G : GradedBimodule.{u, u} (SymmetricAlgebra.evenGrading k (Dual k h)))

/-- `v ↦ v` under `ℕ[v^±] → ℤ[v^±]`. -/
theorem mapRingHom_T (n : ℤ) :
    AddMonoidAlgebra.mapRingHom ℤ (Nat.castRingHom ℤ) (T n : ℕ[T;T⁻¹]) = T n := by
  change AddMonoidAlgebra.mapRingHom ℤ (Nat.castRingHom ℤ) (AddMonoidAlgebra.single n 1) =
    AddMonoidAlgebra.single n 1
  rw [AddMonoidAlgebra.mapRingHom_single, map_one]

/-- Multiplication by the unit `vⁿ` commutes with sums. -/
theorem T_smul_finsum {ι E : Type*} [AddCommGroup E] [Module ℤ[T;T⁻¹] E] (n : ℤ) (f : ι → E) :
    (T n : ℤ[T;T⁻¹]) • ∑ᶠ x, f x = ∑ᶠ x, (T n : ℤ[T;T⁻¹]) • f x := by
  have hu : IsUnit (T n : ℤ[T;T⁻¹]) := isUnit_T n
  exact AddMonoidHom.map_finsum_of_injective
    (DistribSMul.toAddMonoidHom E (T n : ℤ[T;T⁻¹])) (fun a b hab ↦ hu.smul_left_cancel.1 hab) f

/-- `ch^Δ(G(n)) = vⁿ ch^Δ(G)`. -/
theorem standardCharacter_shift (n : ℤ) :
    P.standardCharacter cs (G⟦n⟧) = (T n : ℤ[T;T⁻¹]) • P.standardCharacter cs G := by
  unfold CoxeterMatrix.Realization.standardCharacter
  rw [T_smul_finsum]
  refine finsum_congr fun x ↦ ?_
  rw [standardFiltrationPoly_shift, map_mul, mapRingHom_T, mul_smul]

/-- `ch^∇(G(n)) = v⁻ⁿ ch^∇(G)`: the `∇`-character records shifts with `v` and `v⁻¹` exchanged. -/
theorem costandardCharacter_shift (n : ℤ) :
    P.costandardCharacter cs (G⟦n⟧) = (T (-n) : ℤ[T;T⁻¹]) • P.costandardCharacter cs G := by
  unfold CoxeterMatrix.Realization.costandardCharacter
  rw [T_smul_finsum]
  refine finsum_congr fun x ↦ ?_
  rw [costandardFiltrationPoly_shift, map_mul, mapRingHom_T, map_mul, invert_T, mul_smul]

/-- `ch^∇(G) = v + H_s` for the multiplicities of `B_s` (`h^∇_1 = v⁻¹`, `h^∇_s = 1`): the same as
`ch^Δ(B_s)`. -/
theorem costandardCharacter_of_Bs (s : B) (h1 : P.costandardFiltrationPoly cs G 1 = T (-1))
    (hs : P.costandardFiltrationPoly cs G (cs.simple s) = 1)
    (h0 : ∀ x, x ≠ 1 → x ≠ cs.simple s → P.costandardFiltrationPoly cs G x = 0) :
    P.costandardCharacter cs G =
      (T 1 : ℤ[T;T⁻¹]) • 1 + cs.iwahoriHeckeStandard _ (cs.simple s) := by
  classical
  have hne : cs.simple s ≠ 1 := CoxeterSystem.KLBasisSanity.simple_ne_one cs s
  rw [CoxeterMatrix.Realization.costandardCharacter,
    finsum_eq_sum_of_support_subset (s := {1, cs.simple s}) _ (fun x hx ↦ by
      by_contra hx'
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or] at hx'
      exact hx (by simp [h0 x hx'.1 hx'.2])),
    Finset.sum_pair hne.symm, h1, hs, mapRingHom_T, invert_T, neg_neg, map_one, map_one, one_smul,
    CoxeterMatrix.Realization.Sanity.iwahoriHeckeStandard_one_soergel]

/-- `R = Sym(𝔥^*)`. -/
abbrev Poly (k h : Type u) [CommRing k] [AddCommGroup h] [Module k h] : Type u :=
  SymmetricAlgebra k (Dual k h)

/-- The action of `R ⊗ R` on `R_x[ν]`. -/
theorem smul_commBimod (x : W) (ν : ℤ) (t : Poly k h ⊗[k] Poly k h)
    (m : (P.gradedStandardBimodule cs x ν).commBimod) :
    (show Poly k h from t • m) = Algebra.TensorProduct.productMap (AlgHom.id k (Poly k h))
      (P.polyAction cs x) t * (show Poly k h from m) :=
  ((P.stdToCommBimod cs x ν).map_smul t m).symm

/-- `x (x⁻¹ f) = f`. -/
theorem polyAction_polyAction_inv (x : W) (f : Poly k h) :
    P.polyAction cs x (P.polyAction cs x⁻¹ f) = f := by
  rw [← AlgHom.comp_apply, ← polyAction_mul', mul_inv_cancel, polyAction_one', AlgHom.id_apply]

/-- The right `R`-linear map `m ↦ x⁻¹(a m)` on `R_x[ν]`, as a function of `a`. -/
noncomputable def dualOf (x : W) (ν : ℤ) :
    (P.gradedStandardBimodule cs x (-ν)).commBimod →ₗ[Poly k h ⊗[k] Poly k h]
      Bimodule.AddDual (Poly k h ⊗[k] Poly k h) (Poly k h)
        (P.gradedStandardBimodule cs x ν).commBimod where
  toFun a := (P.polyAction cs x⁻¹).toLinearMap.toAddMonoidHom.comp
    (AddMonoidHom.mulLeft (show Poly k h from a))
  map_add' a b := AddMonoidHom.ext fun m ↦ (congrArg (P.polyAction cs x⁻¹)
    (add_mul (show Poly k h from a) b m)).trans (map_add _ _ _)
  map_smul' t a := AddMonoidHom.ext fun m ↦ by
    change P.polyAction cs x⁻¹ ((show Poly k h from t • a) * (show Poly k h from m)) =
      P.polyAction cs x⁻¹ ((show Poly k h from a) * (show Poly k h from t • m))
    rw [smul_commBimod, smul_commBimod]
    ring_nf

/-- `x⁻¹ (x f) = f`. -/
theorem polyAction_inv_polyAction (x : W) (f : Poly k h) :
    P.polyAction cs x⁻¹ (P.polyAction cs x f) = f := by
  rw [← AlgHom.comp_apply, ← polyAction_mul', inv_mul_cancel, polyAction_one', AlgHom.id_apply]

/-- `m ↦ x⁻¹(a m)` is homogeneous of degree `n` exactly when `a ∈ R^{n-ν}`. -/
theorem dualOf_mem_dualPiece (x : W) (ν n : ℤ) (a : Poly k h) :
    dualOf P cs x ν a ∈ (P.gradedStandardBimodule cs x ν).dualPiece n ↔
      a ∈ SymmetricAlgebra.evenGrading k (Dual k h) (n - ν) := by
  constructor
  · rintro ⟨-, h⟩
    have h1 := h (-ν) _ (P.one_mem_gradedStandardBimodule cs x ν)
    have h2 := P.polyAction_mem_evenGrading cs x h1
    change P.polyAction cs x (P.polyAction cs x⁻¹ (a * 1)) ∈ _ at h2
    rwa [polyAction_polyAction_inv, mul_one, neg_add_eq_sub] at h2
  · refine fun ha ↦ ⟨fun r m ↦ ?_, fun d m hm ↦ ?_⟩
    · change P.polyAction cs x⁻¹ (a * (show Poly k h from ((1 : Poly k h) ⊗ₜ[k] r) • m)) =
        P.polyAction cs x⁻¹ (a * (show Poly k h from m)) * r
      rw [smul_commBimod, Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul,
        mul_left_comm, map_mul, polyAction_inv_polyAction, mul_comm]
    · have h1 := P.polyAction_mem_evenGrading cs x⁻¹ (SetLike.mul_mem_graded ha
        (show (show Poly k h from m) ∈ SymmetricAlgebra.evenGrading k (Dual k h) (d + ν) from hm))
      rwa [show n - ν + (d + ν) = d + n by ring] at h1

/-- The dual of `R_x[ν]` is `R_x[-ν]`: an isomorphism of `R`-bimodules that matches the pieces. -/
theorem exists_dual_equiv (x : W) (ν : ℤ) :
    ∃ e : (P.gradedStandardBimodule cs x (-ν)).commBimod ≃ₗ[Poly k h ⊗[k] Poly k h]
        (P.gradedStandardBimodule cs x ν).dual,
      ∀ (n : ℤ) (a : (P.gradedStandardBimodule cs x (-ν)).commBimod),
        (e a : Bimodule.AddDual _ _ _) ∈ (P.gradedStandardBimodule cs x ν).dualPiece n ↔
          a ∈ ((P.gradedStandardBimodule cs x (-ν)).grading n :
            Set (P.gradedStandardBimodule cs x (-ν)).bimod) := by
  have hinj : Function.Injective (dualOf P cs x ν) := fun a b hab ↦ by
    have h1 := congrArg (P.polyAction cs x) (DFunLike.congr_fun hab (1 : Poly k h))
    change P.polyAction cs x (P.polyAction cs x⁻¹ ((show Poly k h from a) * 1)) =
      P.polyAction cs x (P.polyAction cs x⁻¹ ((show Poly k h from b) * 1)) at h1
    rwa [polyAction_polyAction_inv, polyAction_polyAction_inv, mul_one, mul_one] at h1
  have hrange : LinearMap.range (dualOf P cs x ν) = (P.gradedStandardBimodule cs x ν).dual := by
    refine le_antisymm ?_ (Submodule.span_le.2 ?_)
    · rintro _ ⟨a, rfl⟩
      refine DirectSum.Decomposition.inductionOn (SymmetricAlgebra.evenGrading k (Dual k h))
        (motive := fun a : Poly k h ↦ dualOf P cs x ν a ∈ (P.gradedStandardBimodule cs x ν).dual)
        ?_ (fun {i} a ↦ ?_) (fun a b ha hb ↦ ?_) a
      · exact Eq.mpr (congrArg (· ∈ _) (map_zero (dualOf P cs x ν))) (zero_mem _)
      · have h1 := (dualOf_mem_dualPiece P cs x ν (i + ν) a).2 (by
          rw [add_sub_cancel_right]; exact a.2)
        exact Submodule.subset_span ⟨h1.1, _, h1.2⟩
      · exact Eq.mpr (congrArg (· ∈ _) (map_add (dualOf P cs x ν) a b)) (add_mem ha hb)
    · rintro f ⟨hf, -⟩
      refine ⟨P.polyAction cs x (f (1 : Poly k h)), AddMonoidHom.ext fun (m : Poly k h) ↦ ?_⟩
      have h2 : ((1 : Poly k h) ⊗ₜ[k] P.polyAction cs x⁻¹ m) •
          (show (P.gradedStandardBimodule cs x ν).commBimod from (1 : Poly k h)) = m := by
        refine (smul_commBimod P cs x ν _ _).trans ?_
        rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul]
        exact (congrArg (· * (1 : Poly k h)) (polyAction_polyAction_inv P cs x m)).trans (mul_one m)
      have h1 := hf (P.polyAction cs x⁻¹ m) (1 : Poly k h)
      rw [h2] at h1
      change P.polyAction cs x⁻¹ (P.polyAction cs x (f (1 : Poly k h)) * m) = f m
      rw [map_mul, polyAction_inv_polyAction, h1]
  refine ⟨(LinearEquiv.ofInjective _ hinj).trans (LinearEquiv.ofEq _ _ hrange), fun n a ↦ ?_⟩
  refine (dualOf_mem_dualPiece P cs x ν n a).trans ?_
  rw [sub_eq_add_neg]
  rfl

/-- `ch^∇(R(ν)) = v^{-ν}` for the trivial group, `R = ℚ[x]`. -/
theorem costandardCharacter_trivial (ν : ℤ) :
    trivialRealization.costandardCharacter (CoxeterMatrix.A 0).toCoxeterSystem
      (trivialRealization.gradedStandardBimodule (CoxeterMatrix.A 0).toCoxeterSystem 1 ν) =
        (T (-ν) : ℤ[T;T⁻¹]) • 1 := by
  have := subsingleton_group
  unfold CoxeterMatrix.Realization.costandardCharacter
  rw [finsum_eq_single _ 1 fun y hy ↦ absurd (Subsingleton.elim y 1) hy,
    costandardFiltrationPoly_trivial, mapRingHom_T, invert_T,
    CoxeterMatrix.Realization.Sanity.iwahoriHeckeStandard_one_soergel]

section RankOne

/-- `ch^∇(R_x[ν]) = v^{ℓ(x) - ν} H_x` (type `A₁`, `ℚ`): the exponent is that of `∇_x(ν - ℓ(x))`
with its sign changed. -/
theorem costandardCharacter_gradedStandardBimodule (x : (CoxeterMatrix.A 1).Group) (ν : ℤ) :
    a1Rat.costandardCharacter csA1 (a1Rat.gradedStandardBimodule csA1 x ν) =
      (T (csA1.length x - ν) : ℤ[T;T⁻¹]) • csA1.iwahoriHeckeStandard _ x := by
  unfold CoxeterMatrix.Realization.costandardCharacter
  rw [finsum_eq_single _ x fun y hy ↦ by
      rw [costandardFiltrationPoly_of_ne hy, map_zero, map_zero, zero_smul],
    costandardFiltrationPoly_self, mapRingHom_T, invert_T, neg_sub]

/-- `ch^Δ(R_x[ν]) = v^{ν + ℓ(x)} H_x` (type `A₁`, `ℚ`). -/
theorem standardCharacter_gradedStandardBimodule (x : (CoxeterMatrix.A 1).Group) (ν : ℤ) :
    a1Rat.standardCharacter csA1 (a1Rat.gradedStandardBimodule csA1 x ν) =
      (T (ν + csA1.length x) : ℤ[T;T⁻¹]) • csA1.iwahoriHeckeStandard _ x := by
  unfold CoxeterMatrix.Realization.standardCharacter
  rw [finsum_eq_single _ x fun y hy ↦ by
      rw [standardFiltrationPoly_of_ne hy, map_zero, zero_smul],
    standardFiltrationPoly_self, mapRingHom_T]

/-- `ch^∇(∇_s) = H_s` (type `A₁`, `ℚ`). -/
theorem costandardCharacter_costandardObject :
    a1Rat.costandardCharacter csA1 nablaSA1 = csA1.iwahoriHeckeStandard _ (csA1.simple 0) := by
  refine (costandardCharacter_gradedStandardBimodule _ _).trans ?_
  rw [sub_self, T_zero, one_smul]

/-- The `∇`-character of a shifted copy of `R` or of `R_s` is the `Δ`-character of its dual,
`ch^∇(R_x[ν]) = ch^Δ(R_x[-ν])` (type `A₁`, `ℚ`; `R_x[-ν]` is the dual of `R_x[ν]` by
`exists_dual_equiv`). -/
theorem costandardCharacter_eq_standardCharacter_dual (x : (CoxeterMatrix.A 1).Group) (ν : ℤ) :
    a1Rat.costandardCharacter csA1 (a1Rat.gradedStandardBimodule csA1 x ν) =
      a1Rat.standardCharacter csA1 (a1Rat.gradedStandardBimodule csA1 x (-ν)) := by
  rw [costandardCharacter_gradedStandardBimodule, standardCharacter_gradedStandardBimodule,
    neg_add_eq_sub]

end RankOne

end ComplementaryLemmas.SoergelCharacter
