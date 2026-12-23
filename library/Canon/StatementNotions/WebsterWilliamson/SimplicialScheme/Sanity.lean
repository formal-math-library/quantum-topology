import Canon.Lemmas.StatementNotions.WebsterWilliamson.Simplicial.SchemeSites
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Simplicial.Schemes

/-!
# Tests for the étale site of a simplicial scheme

The simplicial scheme of a quotient is a quotient of `E G × X` and consists of schemes, étale maps
are the étale morphisms of schemes, and the sheaves are those presheaves that are sheaves on the
étale site of each of the schemes.
-/

namespace WebsterWilliamson.SimplicialEtale.Sanity

open AlgebraicGeometry CategoryTheory Opposite QuotientStack Simplicial

variable {k : Type} [Field k]

/-- The simplicial scheme of a quotient stack `[X / G]` is the quotient of `E G × X` by `G`: its
simplices are the orbits of `G` on `G ^ (n + 1) × X`. -/
theorem exists_quotientMap (S : QuotientStack k) :
    ∃ π : ∀ (A : CommAlgCat.{0} k) (n : SimplexCategory),
        (Fin (n.len + 1) → S.Group A) × S.Points A → (S.simplicialScheme.obj A).obj (op n),
      (∀ A n, Function.Surjective (π A n)) ∧
      (∀ A n x y, π A n x = π A n y ↔ ∃ t : S.Group A, y = (fun j ↦ x.1 j * t⁻¹, t • x.2)) ∧
      (∀ A {m n : SimplexCategory} (φ : m ⟶ n) x,
        (S.simplicialScheme.obj A).map φ.op (π A n x) = π A m (x.1 ∘ φ.toOrderHom, x.2)) ∧
      ∀ {A B : CommAlgCat.{0} k} (f : A →ₐ[k] B) n x,
        (S.simplicialScheme.map (CommAlgCat.ofHom f)).app (op n) (π A n x) =
          π B n (fun j ↦ mapGroup f (x.1 j), mapPoint f x.2) := by
  refine ⟨fun A n x ↦ orbitSimplex x.2 x.1, fun A n y ↦ ?_, fun A n x y ↦ ?_, fun A m n φ x ↦ rfl,
    fun f n x ↦ mapSimplex_orbitSimplex f x.2 x.1⟩
  · exact ⟨(simplexEdge y, firstVertex y), orbitSimplex_eq_iff.2 ⟨by simp, by simp⟩⟩
  · refine orbitSimplex_eq_iff.trans ⟨fun ⟨h, h'⟩ ↦ ⟨(y.1 0)⁻¹ * x.1 0,
      Prod.ext (funext fun j ↦ ?_) ?_⟩, ?_⟩
    · have h' : y.1 j * (y.1 0)⁻¹ * x.1 0 = x.1 j := h' j
      change y.1 j = x.1 j * _
      rw [← h']
      group
    · have h : x.1 0 • x.2 = y.1 0 • y.2 := h
      change y.2 = ((y.1 0)⁻¹ * x.1 0) • x.2
      rw [mul_smul, h, inv_smul_smul]
    · rintro ⟨t, rfl⟩
      refine ⟨?_, fun j ↦ ?_⟩
      · change x.1 0 • x.2 = (x.1 0 * t⁻¹) • t • x.2
        rw [mul_smul, inv_smul_smul]
      · change x.1 j * t⁻¹ * (x.1 0 * t⁻¹)⁻¹ * x.1 0 = x.1 j
        group

section Etale

variable {L A : CommAlgCat.{0} k}

/-- A map to an affine scheme is étale, if the map of functions is. -/
theorem isEtalePoint_iff_formallyEtale (f : L ⟶ A) :
    IsEtalePoint (X := coyoneda.obj (op L)) f ↔ f.hom.toRingHom.FormallyEtale := by
  let : Algebra L A := f.hom.toRingHom.toAlgebra
  refine Iff.trans ?_ (Algebra.FormallyEtale.iff_comp_bijective (R := L) (A := A)).symm
  refine ⟨fun h C _ _ I hI ↦ ?_, fun h B I hI y g e ↦ ?_⟩
  · let : Algebra k C := ((algebraMap L C).comp (algebraMap k L)).toAlgebra
    have : IsScalarTower k L C := .of_algebraMap_eq fun _ ↦ rfl
    have : IsScalarTower k L A := .of_algebraMap_eq fun c ↦ (f.hom.commutes c).symm
    let y : L ⟶ .of k C := CommAlgCat.ofHom (IsScalarTower.toAlgHom k L C)
    refine Function.bijective_iff_existsUnique _ |>.2 fun b ↦ ?_
    obtain ⟨c, ⟨h₁, h₂⟩, h₃⟩ := h (.of k C) I hI y (b.restrictScalars k)
      (CommAlgCat.hom_ext (AlgHom.ext b.commutes))
    refine ⟨⟨c.toRingHom, fun r ↦ congr(($h₂).hom r)⟩, AlgHom.ext fun r ↦ congr($h₁ r),
      fun c' hc' ↦ AlgHom.ext fun r ↦ ?_⟩
    exact congr($(h₃ (c'.restrictScalars k) ⟨AlgHom.ext fun r ↦ congr($hc' r),
      CommAlgCat.hom_ext (AlgHom.ext c'.commutes)⟩) r)
  · let : Algebra L B := y.hom.toRingHom.toAlgebra
    obtain ⟨c, h₁, h₂⟩ := (Function.bijective_iff_existsUnique _).1 (h I hI)
      ⟨g.toRingHom, fun r ↦ congr(($e).hom r)⟩
    refine ⟨⟨c.toRingHom, fun r ↦ ?_⟩, ⟨AlgHom.ext fun r ↦ congr($h₁ r),
      CommAlgCat.hom_ext (AlgHom.ext c.commutes)⟩, fun c' hc' ↦ AlgHom.ext fun r ↦ ?_⟩
    · exact (congrArg c (f.hom.commutes r).symm).trans
        ((c.commutes (algebraMap k L r)).trans (y.hom.commutes r))
    · exact congr($(h₂ ⟨c'.toRingHom, fun r ↦ congr(($(hc'.2)).hom r)⟩
        (AlgHom.ext fun r ↦ congr($(hc'.1) r))) r)

/-- A map from an affine scheme of finite type to a scheme that is locally of finite type is étale
if and only if it is an étale morphism of schemes. -/
theorem isEtalePoint_iff_etale {Z : Over (Spec (.of k))} [LocallyOfFiniteType Z.hom]
    (hA : Algebra.FiniteType k A) (z : spec k A ⟶ Z) :
    IsEtalePoint (X := (algSpec (.of k)).rightOp ⋙ yoneda.obj Z) (A := A) z ↔ Etale z.left :=
  WebsterWilliamson.isEtalePoint_iff_etale hA z

/-- The schemes that are étale over an affine scheme, regarded as a simplicial scheme, are the étale
algebras over it, one for every degree. -/
theorem exists_equiv_etale (hL : Algebra.FiniteType k L) :
    ∃ e : SimplicialEtale (coyoneda.obj (op L) ⋙ Functor.const _) ≃
        SimplexCategory × {p : (A : CommAlgCat.{0} k) × (L ⟶ A) // p.2.hom.toRingHom.Etale},
      ∀ p, (e p).1 = p.degree ∧ (e p).2.1 = ⟨p.ring, p.simplex⟩ := by
  have key (A : CommAlgCat.{0} k) (f : L ⟶ A) : f.hom.toRingHom.Etale ↔
      Algebra.FiniteType k A ∧ IsEtalePoint (X := coyoneda.obj (op L)) f := by
    let : Algebra L A := f.hom.toRingHom.toAlgebra
    have : IsScalarTower k L A := .of_algebraMap_eq fun c ↦ (f.hom.commutes c).symm
    have : IsNoetherianRing L := Algebra.FiniteType.isNoetherianRing k L
    rw [isEtalePoint_iff_formallyEtale]
    refine ⟨fun h ↦ ⟨hL.trans (RingHom.finiteType_algebraMap.1
      (RingHom.FiniteType.of_finitePresentation h.finitePresentation)), h.formallyEtale⟩,
      fun ⟨h, h'⟩ ↦ ?_⟩
    have := Algebra.FinitePresentation.of_finiteType.1
      (Algebra.FiniteType.of_restrictScalars_finiteType k L A)
    have : Algebra.FormallyEtale L A := h'
    exact (RingHom.etale_algebraMap (R := L) (S := A)).2 ⟨‹_›, ‹_›⟩
  exact ⟨{
    toFun p := ⟨p.degree, ⟨p.ring, p.simplex⟩, (key _ _).2 ⟨p.finiteType, p.isEtalePoint⟩⟩
    invFun p := ⟨p.1, p.2.1.1, p.2.1.2, ((key _ _).1 p.2.2).1, ((key _ _).1 p.2.2).2⟩
    left_inv _ := rfl
    right_inv _ := rfl }, fun _ ↦ ⟨rfl, rfl⟩⟩

end Etale

section Site

variable {X : CommAlgCat.{0} k ⥤ SSet.{0}} {p q : SimplicialEtale X} {A : CommAlgCat.{0} k}

/-- A morphism to a scheme over the scheme of vertices lies over one of the vertices. -/
theorem nonempty_hom_equiv (p : SimplicialEtale X) (y hA hy) :
    Nonempty ((p ⟶ (⟨⦋0⦌, A, y, hA, hy⟩ : SimplicialEtale X)) ≃ (i : Fin (p.degree.len + 1)) ×
      {f : A →ₐ[k] p.ring //
        (X.obj p.ring).map (SimplexCategory.const ⦋0⦌ p.degree i).op p.simplex =
          (X.map (CommAlgCat.ofHom f)).app (op ⦋0⦌) y}) := by
  have h (f : p ⟶ (⟨⦋0⦌, A, y, hA, hy⟩ : SimplicialEtale X)) :
      SimplexCategory.const ⦋0⦌ p.degree (f.face.toOrderHom 0) = f.face := by
    obtain ⟨i, hi⟩ := SimplexCategory.exists_eq_const_of_zero f.face
    rw [hi]
    rfl
  exact ⟨⟨fun f ↦ ⟨f.face.toOrderHom 0, f.algHom, by rw [h]; exact f.map_simplex⟩,
    fun f ↦ ⟨_, f.2.1, f.2.2⟩, fun f ↦ Hom.ext (h f) rfl, fun f ↦ rfl⟩⟩

/-- Morphisms in one degree cover a scheme if and only if they are jointly surjective. -/
theorem ofArrows_mem_topology_iff {ι : Type} (q : ι → SimplicialEtale X) (f : ∀ i, q i ⟶ p)
    (hf : ∀ i, IsIso (f i).face) : Sieve.ofArrows q f ∈ topology X p ↔
      ∀ P, ∃ i, P ∈ Set.range (PrimeSpectrum.comap (f i).algHom.toRingHom) :=
  SimplicialEtale.ofArrows_mem_topology_iff q f

/-- A scheme with points is not covered by a morphism from a scheme of lower degree. -/
theorem subsingleton_ring (f : q ⟶ p) (h : q.degree.len < p.degree.len)
    (hf : Sieve.generate (.singleton f) ∈ topology X p) : Subsingleton p.ring := by
  by_contra hp
  rw [not_subsingleton_iff_nontrivial] at hp
  obtain ⟨r, g, ⟨s, a, b, ⟨⟩, rfl⟩, ⟨hg, -⟩, -⟩ := hf (Classical.arbitrary _)
  have : Mono f.face := @mono_of_mono _ _ _ _ _ f.face a.face (@IsIso.mono_of_iso _ _ _ _ _ hg)
  exact h.not_ge (SimplexCategory.le_of_mono f.face)

/-- The simplicial scheme of the quotient of a variety by an algebraic group consists of schemes,
and a presheaf on its étale site is a sheaf if and only if it is a sheaf on the étale site of each
of these schemes. -/
theorem exists_isSheaf_iff (S : QuotientStack k) [S.IsAlgebraic] :
    ∃ (Z : SimplexCategory → Over (Spec (.of k))) (_ : ∀ n, LocallyOfFiniteType (Z n).hom)
      (e : ∀ n, S.simplicialScheme ⋙ (evaluation _ _).obj (op n) ≅
        (algSpec (.of k)).rightOp ⋙ yoneda.obj (Z n)),
      ∀ P : (SimplicialEtale S.simplicialScheme)ᵒᵖ ⥤ Type, Presheaf.IsSheaf (topology _) P ↔
        ∀ n, Presheaf.IsSheaf (Scheme.AffineEtale.topology (Z n).left)
          ((ofScheme (e n)).op ⋙ P) := by
  choose Z hZ e using S.exists_scheme_simplicialScheme
  exact ⟨Z, hZ, fun n ↦ (e n).some, isSheaf_iff _⟩

end Site

end WebsterWilliamson.SimplicialEtale.Sanity
