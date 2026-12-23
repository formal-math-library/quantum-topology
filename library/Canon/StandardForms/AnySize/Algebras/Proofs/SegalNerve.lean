import Canon.CobordismGeneral.Algebras.Proofs.Nerve
import Canon.StandardForms.AnySize.Algebras.Proofs.SegalCategories
import Canon.Lemmas.CobordismGeneral.Nerves.GroupoidSquare
import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.Lemmas.HigherCat.PiWeakEquivalence

/-!
# The symmetric monoidal 2-fold Segal space of Segal categories

Let `G` be a functor from Segal's category to simplicial categories that satisfies
`StandardForms.AnySize.Algebras.IsSegalCategories`.  Then the nerves of the groupoids of chains of
arrows of `G` form a symmetric monoidal 2-fold Segal space, in general not complete.  The gluing
squares at one label are homotopy pullbacks; those at `m` labels follow along the Segal maps.

## Main results

* `StandardForms.AnySize.Algebras.IsSegalCategories.isSymmetricMonoidal_gammaDoubleNerve`
-/

universe u

open CategoryTheory Limits Simplicial Opposite HigherCat CobordismGeneral.Nerves

noncomputable section

namespace StandardForms.AnySize.Algebras

open CobordismGeneral.Algebras

variable (G : SegalGamma ⥤ SimplexCategoryᵒᵖ ⥤ Cat.{u, u})

/-- The simplicial space of the groupoids of chains of `q` arrows in the value at `⟨m⟩`. -/
abbrev chainSpaces (m : SegalGamma) (q : SimplexCategoryᵒᵖ) : SimplicialObject SSet.{u} :=
  G.obj m ⋙ isoNerveFunctor ⋙ (evaluation _ _).obj q

/-- The map of simplicial spaces of chains induced by a map of `Γ`. -/
abbrev chainSpacesMap {m m' : SegalGamma} (g : m ⟶ m') (q : SimplexCategoryᵒᵖ) :
    chainSpaces G m q ⟶ chainSpaces G m' q :=
  Functor.whiskerRight (G.map g) (isoNerveFunctor ⋙ (evaluation _ _).obj q)

variable {G} (hG : IsSegalCategories G)

namespace IsSegalCategories

include hG in
/-- The two parts of a string glue at one label. -/
theorem isGlueSquare (a b : ℕ) :
    IsGlueSquare (headFunctor G (1 : ℕ) a b) (tailFunctor G (1 : ℕ) a b)
      (vertexPull (G.obj (1 : ℕ)) a (Fin.last a)) (vertexPull (G.obj (1 : ℕ)) b 0) where
  w := by
    change ((G.obj (1 : ℕ)).map _ ≫ (G.obj (1 : ℕ)).map _).toFunctor =
      ((G.obj (1 : ℕ)).map _ ≫ (G.obj (1 : ℕ)).map _).toFunctor
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, const_last_subinterval_eq]
  faithful := hG.glue_faithful a b
  full := hG.glue_full a b
  essSurj := hG.glue_essSurj a b

include hG in
/-- An isomorphism out of one vertex of a string lifts to the string. -/
theorem exists_lift_vertex (p : ℕ) (v : Fin (p + 1)) (x : (G.obj (1 : ℕ)).obj (op ⦋p⦌))
    (c : (G.obj (1 : ℕ)).obj (op ⦋0⦌)) (φ : (vertexPull (G.obj (1 : ℕ)) p v).obj x ≅ c) :
    ∃ (y : (G.obj (1 : ℕ)).obj (op ⦋p⦌)) (e : x ≅ y)
      (h : (vertexPull (G.obj (1 : ℕ)) p v).obj y = c),
      (vertexPull (G.obj (1 : ℕ)) p v).map e.hom = φ.hom ≫ eqToHom h.symm := by
  classical
  let V := vertexPull (G.obj (1 : ℕ)) p
  let b : Fin (p + 1) → (G.obj (1 : ℕ)).obj (op ⦋0⦌) := fun i => if i = v then c else (V i).obj x
  let β : ∀ i, (V i).obj x ≅ b i := fun i =>
    if h : i = v then eqToIso (congrArg (fun j => (V j).obj x) h) ≪≫ φ ≪≫ eqToIso (if_pos h).symm
    else eqToIso (if_neg h).symm
  obtain ⟨y, e, h, he⟩ := hG.exists_lift p x b β
  have hv : b v = c := if_pos rfl
  refine ⟨y, e, (h v).trans hv, (he v).trans ?_⟩
  simp [β, V]

include hG in
/-- At one label the chains of every length form a Segal space. -/
theorem isSegalSpace_chainSpaces_one (q : SimplexCategoryᵒᵖ) :
    IsSegalSpace (chainSpaces G (1 : ℕ) q) :=
  ⟨fun _ => kanComplex_isoNerve_obj _ _, fun a b => isHomotopyPullback_nerveMap
    ((hG.isGlueSquare a b).core_whiskeringRight (Fin (q.unop.len + 1)))
    (exists_lift_core_whiskeringRight (hG.exists_lift_vertex a (Fin.last a)) _)⟩

include hG in
/-- The Segal maps are weak equivalences on the groupoids of chains. -/
theorem isWeakEquivalence_chainSpacesMap (m : ℕ) (p q : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence
      (Pi.lift fun β : Fin m => (chainSpacesMap G (SegalGamma.segalMorphism m β) q).app p) :=
  isWeakEquivalence_pi_lift_nerveMap _
    (isEquivalence_pi_core_whiskeringRight _ _ (hG.singletons m p))

include hG in
/-- At every set of labels the chains of every length form a Segal space. -/
theorem isSegalSpace_chainSpaces (m : ℕ) (q : SimplexCategoryᵒᵖ) :
    IsSegalSpace (chainSpaces G m q) := by
  have h₁ := hG.isSegalSpace_chainSpaces_one q
  have hm : ∀ k : ℕ, SSet.KanComplex ((chainSpaces G m q) _⦋k⦌) :=
    fun _ => kanComplex_isoNerve_obj _ _
  refine ⟨hm, fun a b => ?_⟩
  set X := chainSpaces G m q
  set Y := chainSpaces G (1 : ℕ) q
  set π : Fin m → (X ⟶ Y) := fun β => chainSpacesMap G (SegalGamma.segalMorphism m β) q
  set σ : (⦋a⦌ : SimplexCategory) ⟶ ⦋a + b⦌ :=
    SimplexCategory.subinterval (n := a + b) 0 a (by omega)
  set τ : (⦋b⦌ : SimplexCategory) ⟶ ⦋a + b⦌ :=
    SimplexCategory.subinterval (n := a + b) a b le_rfl
  set u : (⦋0⦌ : SimplexCategory) ⟶ ⦋a⦌ := SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a)
  set u' : (⦋0⦌ : SimplexCategory) ⟶ ⦋b⦌ := SimplexCategory.const ⦋0⦌ ⦋b⦌ 0
  have w : X.map σ.op ≫ X.map u.op = X.map τ.op ≫ X.map u'.op := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, const_last_subinterval_eq]
  have := hm a
  have := hm b
  have := hm 0
  have := h₁.1 a
  have := h₁.1 b
  have := h₁.1 0
  have := h₁.1 (a + b)
  refine IsHomotopyPullback.of_isWeakEquivalence_lift w ?_
  have hw : Y.map σ.op ≫ Y.map u.op = Y.map τ.op ≫ Y.map u'.op := (h₁.2 a b).w
  have hlift : IsWeakEquivalence (hoPullback.lift hw) := (h₁.2 a b).isWeakEquivalence_lift
  have hf : ∀ β, X.map u.op ≫ (π β).app (op ⦋0⦌) = (π β).app (op ⦋a⦌) ≫ Y.map u.op :=
    fun β => (π β).naturality _
  have hg : ∀ β, X.map u'.op ≫ (π β).app (op ⦋0⦌) = (π β).app (op ⦋b⦌) ≫ Y.map u'.op :=
    fun β => (π β).naturality _
  let Φ := Pi.lift fun β => hoPullback.map ((π β).app (op ⦋a⦌)) ((π β).app (op ⦋b⦌))
    ((π β).app (op ⦋0⦌)) (hf β) (hg β)
  have hΦ : IsWeakEquivalence Φ :=
    isWeakEquivalence_pi_lift_hoPullback_map (fun β => (π β).app (op ⦋a⦌))
      (fun β => (π β).app (op ⦋b⦌)) (fun β => (π β).app (op ⦋0⦌)) hf hg
      (hG.isWeakEquivalence_chainSpacesMap m _ q) (hG.isWeakEquivalence_chainSpacesMap m _ q)
      (hG.isWeakEquivalence_chainSpacesMap m _ q)
  have := kanComplex_hoPullback (Y.map u.op) (Y.map u'.op)
  have hcomp : IsWeakEquivalence ((Pi.lift fun β => (π β).app (op ⦋a + b⦌)) ≫
      Limits.Pi.map fun _ : Fin m => hoPullback.lift hw) :=
    (hG.isWeakEquivalence_chainSpacesMap m _ q).comp
      (isWeakEquivalence_pi_map fun _ => hlift)
  have heq : hoPullback.lift w ≫ Φ = (Pi.lift fun β => (π β).app (op ⦋a + b⦌)) ≫
      Limits.Pi.map fun _ : Fin m => hoPullback.lift hw := by
    refine Limits.Pi.hom_ext _ _ fun β => ?_
    rw [Category.assoc, Category.assoc, Limits.Pi.map_π, Pi.lift_π, Pi.lift_π_assoc]
    refine hoPullback.hom_ext ?_ ?_ ?_
    · simp only [Category.assoc, hoPullback.map_fst, hoPullback.lift_fst_assoc,
        hoPullback.lift_fst]
      exact (π β).naturality _
    · simp only [Category.assoc, hoPullback.map_snd, hoPullback.lift_snd_assoc,
        hoPullback.lift_snd]
      exact (π β).naturality _
    · simp only [Category.assoc, hoPullback.map_path, hoPullback.lift_path_assoc,
        hoPullback.lift_path]
      rw [pathSpace.const_map, ← NatTrans.naturality_assoc, ← NatTrans.naturality_assoc]
  exact IsWeakEquivalence.of_comp_right hΦ (heq ▸ hcomp)

include hG in
/-- The nerves of Segal categories form a symmetric monoidal 2-fold Segal space. -/
theorem isSymmetricMonoidal_gammaDoubleNerve : IsSymmetricMonoidal (gammaDoubleNerve G) :=
  ⟨fun m => isNFoldSegal_doubleNerve (G.obj m) (hG.isGroupoid m)
      (hG.isSegalSpace_chainSpaces m),
    fun m k => hG.isWeakEquivalence_chainSpacesMap m (op (k.unop 0)) (op (k.unop 1))⟩

end IsSegalCategories

end StandardForms.AnySize.Algebras
