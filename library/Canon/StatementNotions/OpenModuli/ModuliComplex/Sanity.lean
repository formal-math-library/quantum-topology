/-
Tests for the complexes of chains on the moduli spaces of surfaces.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.MarkedStructures
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.Coefficients
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.Invariants
import Canon.Lemmas.StatementNotions.OpenModuli.OpenClosed.ExchangedDiscs
import Canon.Lemmas.StatementNotions.OpenModuli.OpenClosed.ThinAnnulus
import Canon.StatementNotions.OpenModuli.ModuliComplex

/-!
# Tests for the complexes of chains on the moduli spaces of surfaces

* A family of surfaces over a simplex with a section of a local system is a chain.  Its degree and
  its boundary, isomorphic families and degenerate families.
* In positive dimensions, a cycle of faces of one family over a simplex is a boundary.
* With constant coefficients no surface is a boundary, such as the annulus that is a single collar,
  which has closed boundaries.
* With powers of the determinant lines as coefficients, discs with at most one outgoing boundary are
  no boundaries.  With even powers no surface is one; with odd powers two equal discs are zero.
* Strips of different lengths are different chains; their difference is a boundary.
* The chains are the direct limit of the sections over the simplices, and short exact sequences of
  coefficients give short exact sequences of chains.
* The moduli of discs and annuli without open and closed boundaries are points: with coefficients
  that are a graded vector space there, the homology is that vector space.
-/

noncomputable section

namespace StatementNotions.OpenModuli.ModuliComplexSanity

universe u

open CategoryTheory ChainFactorization Function
open scoped Manifold

variable {L K : Type u} [Field K] [CharZero K] {d e : ℤ} {m n : ℕ}

section LocalSystems

variable {α β : OpenClosedBoundary L} {E F G : LocalSystem K α β}

/-- A family of surfaces over a simplex with a section, as a chain. -/
def simplex (x : TwistedSimplex E n e) : (moduliComplex K α β).obj E := surfaceChain x

/-- Isomorphic families have the same chain. -/
theorem simplex_eq_simplex {x y : TwistedSimplex E n e} (h : x.IsIso y) : simplex x = simplex y :=
  SurfaceChains.surfaceChain_eq_of_isIso h

/-- Families that do not change along a direction of the simplex are zero. -/
theorem simplex_comap_predAbove (i : Fin (n + 1)) (x : TwistedSimplex E n e) :
    simplex (x.comap i.predAbove) = 0 :=
  SurfaceChains.surfaceChain_degenerate i x

/-- The degree of a chain is the dimension of the simplex and the degree of the section. -/
theorem simplex_mem_deg (x : TwistedSimplex E n e) :
    simplex x ∈ (moduliComplex K α β).deg E (n + e) :=
  SurfaceChains.surfaceChain_mem x

/-- The boundary of a family over an interval is its end minus its start. -/
theorem d_simplex (x : TwistedSimplex E 1 e) : (moduliComplex K α β).d E (simplex x) =
    simplex (x.comap (Fin.succAbove 0)) - simplex (x.comap (Fin.succAbove 1)) :=
  SurfaceChains.boundary_surfaceChain_one x

/-- The boundary of a family over a triangle is the alternating sum of its sides. -/
theorem d_simplex_two (x : TwistedSimplex E 2 e) : (moduliComplex K α β).d E (simplex x) =
    simplex (x.comap (Fin.succAbove 0)) - simplex (x.comap (Fin.succAbove 1)) +
      simplex (x.comap (Fin.succAbove 2)) := by
  refine (SurfaceChains.boundary_surfaceChain x).trans ((Fin.sum_univ_three _).trans ?_)
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, neg_one_sq, one_smul,
    neg_smul, ← sub_eq_add_neg]
  rfl

/-- In positive dimensions, a cycle of faces of one family over a simplex is a boundary. -/
theorem exists_d_eq_sum (x : TwistedSimplex E n e) (a : (Fin (m + 2) → Fin (n + 1)) →₀ K)
    (ha : (a.sum fun θ r => ∑ i : Fin (m + 2), Finsupp.single (θ ∘ i.succAbove)
      ((-1) ^ (i : ℕ) * r)) = 0) :
    ∃ c, (moduliComplex K α β).d E c = a.sum fun θ r => r • simplex (x.comap θ) := by
  let cone {k : ℕ} (θ : Fin k → Fin (n + 1)) : SurfaceChains E :=
    surfaceChain (x.comap (Fin.cons 0 θ : Fin (k + 1) → Fin (n + 1)))
  have h (θ : Fin (m + 2) → Fin (n + 1)) :
      SurfaceChains.boundary E (cone θ) = surfaceChain (x.comap θ) -
        ∑ i : Fin (m + 2), (-1 : K) ^ (i : ℕ) • cone (θ ∘ i.succAbove) := by
    rw [SurfaceChains.boundary_surfaceChain, SurfaceChains.faceSum, Fin.sum_univ_succ,
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    refine congrArg₂ _ ?_ (Finset.sum_congr rfl fun i _ => ?_)
    · rw [Fin.val_zero, pow_zero, one_smul, SurfaceChains.surfaceChain_comap_comap]
      rfl
    · rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul, SurfaceChains.surfaceChain_comap_comap]
      exact congrArg (fun θ' => -((-1 : K) ^ (i : ℕ) • surfaceChain (x.comap θ')))
        (funext fun j => Fin.cases rfl (fun j => by simp) j)
  have h0 := congrArg (Finsupp.linearCombination K cone) ha
  rw [map_finsuppSum, map_zero] at h0
  refine ⟨a.sum fun θ r => r • cone θ, (map_finsuppSum (SurfaceChains.boundary E) _ _).trans ?_⟩
  refine Eq.trans (b := a.sum (fun θ r => r • surfaceChain (x.comap θ)) - 0) ?_ (sub_zero _)
  rw [← h0, ← Finsupp.sum_sub]
  refine Finsupp.sum_congr fun θ _ => ?_
  simp only [map_smul, h, smul_sub, map_sum, Finset.smul_sum, Finsupp.linearCombination_single,
    mul_comm _ (a θ), mul_smul]

/-- A section that is zero at one vertex of a simplex gives the zero chain. -/
theorem simplex_eq_zero_of_vertex (x : TwistedSimplex E n e) (i : Fin (n + 1))
    (h : (x.comap fun _ : Fin 1 => i).2 = 0) : simplex x = 0 := by
  obtain ⟨X, s⟩ := x
  obtain rfl : s = 0 := (E.2 _ e).1 (h.trans (map_zero _).symm)
  exact TwistedSimplex.surfaceChain_zero X

/-- Every section at the start of an interval of surfaces differs by a boundary from a section at
its end. -/
theorem exists_d_eq_end_sub_start (X : OpenClosedFamily α β 1)
    (s : E.1.obj (.op (X.comap (Fin.succAbove 1)).simplex) e) :
    ∃ (t : E.1.obj (.op (X.comap (Fin.succAbove 0)).simplex) e) (c : _),
      (moduliComplex K α β).d E c = simplex ⟨_, t⟩ - simplex ⟨_, s⟩ := by
  obtain ⟨t, rfl⟩ := (E.2 (ModuliSimplex.proj (Fin.succAbove 1) X) e).2 s
  exact ⟨_, _, d_simplex ⟨X, t⟩⟩

/-- The constant local system. -/
def constant (M : GradedObject ℤ (ModuleCat.{u} K)) (α β : OpenClosedBoundary L) :
    LocalSystem K α β :=
  ⟨(Functor.const _).obj M, fun _ _ => Function.bijective_id⟩

/-- With constant coefficients, the chain of a surface is no boundary. -/
theorem d_ne_simplex_constant {M : GradedObject ℤ (ModuleCat.{u} K)} {m : M e} (hm : m ≠ 0)
    (X : OpenClosedFamily α β 0) (c) :
    (moduliComplex K α β).d (constant M α β) c ≠ simplex ⟨X, m⟩ := by
  obtain ⟨v, hv⟩ := Module.Projective.exists_dual_ne_zero K hm
  let w (e' : ℤ) : M e' →ₗ[K] K := if h : e' = e then h ▸ v else 0
  have hw : w e = v := dif_pos rfl
  exact SurfaceChains.boundary_ne_surfaceChain_of_map (v := fun _ => w) (fun _ _ _ => rfl)
    (fun h => hv ((LinearMap.congr_fun hw m).symm.trans h)) c

/-- The annulus that is a single collar, from a closed boundary to a closed boundary, is a chain
that is no boundary. -/
theorem d_ne_thinAnnulus (c) :
    (moduliComplex K _ _).d (constant (fun _ => .of K K) _ _) c ≠
      simplex (e := 0) ⟨ThinAnnulus.family L 0, (1 : K)⟩ :=
  d_ne_simplex_constant (M := fun _ => .of K K) one_ne_zero _ c

/-- Families of discs and annuli without open boundaries are isomorphic to constant ones. -/
theorem isIso_comap_const (i : Fin (n + 1))
    {X : OpenClosedFamily (noBoundary L) (noBoundary L) n}
    (hX : ∀ p : X.carrier, IsExceptional p) :
    X.IsIso (X.comap fun _ : Fin (n + 1) => i) fun _ p => p := by
  let Y := X.comap fun _ : Fin (n + 1) => i
  have h0 : IsEmpty (Fin 0 ⊕ Fin 0) := inferInstance
  refine ⟨⟨(OpenClosedFamily.IsIso.refl X).isSmoothEmbedding.1, fun b p v => ?_, fun _ p q h =>
    congrArg X.label (Subtype.ext h.symm)⟩, fun _ => Function.surjective_id,
      fun _ p hp => (hp (hX p)).elim, h0.elim, h0.elim⟩
  obtain ⟨s, t, ht, h⟩ := X.isComplexFamily.oriented (x := p) (I := Y.J b p)
    (Y.isComplexFamily.1 b p) (fun v => ⟨0, 1, one_pos, by rw [zero_smul, one_smul, zero_add]; rfl⟩)
    b v
  have key (D : Plane →L[ℝ] Plane) (hD : D = .id ℝ Plane) :
      D (X.J b p v) = s • D v + t • (show Plane →L[ℝ] Plane from Y.J b p) (D v) := by
    subst hD
    exact h
  exact ⟨s, t, ht, key _ mfderiv_id⟩

/-- So such families over simplices of positive dimension are zero. -/
theorem simplex_eq_zero_of_isExceptional
    {E : LocalSystem K (noBoundary L) (noBoundary L)} {x : TwistedSimplex E (n + 1) e}
    (hx : ∀ p : x.1.carrier, IsExceptional p) : simplex x = 0 := by
  obtain ⟨X, s⟩ := x
  have h : X.IsIso (X.comap fun _ => 0) fun _ p => p := isIso_comap_const 0 hx
  let f : X.simplex ⟶ X.simplex := ⟨(fun _ => 0, fun _ p => p), h⟩
  obtain ⟨t, rfl⟩ := (E.2 f e).2 s
  refine Eq.trans (SurfaceChains.surfaceChain_eq_of_isIso ?_).symm
    ((SurfaceChains.surfaceChain_comap_map id f t).trans
      (SurfaceChains.surfaceChain_comap_eq_zero _ _ 0 rfl))
  exact ⟨ModuliSimplex.proj id X, rfl, rfl⟩

/-- Simplices that are connected by a map are both or neither constant families of discs or annuli
isomorphic to `D`. -/
theorem nonempty_hom {D : OpenClosedFamily (noBoundary L) (noBoundary L) 0}
    (hD : ∀ p : D.carrier, IsExceptional p) {X Y : ModuliSimplex (noBoundary L) _} (f : X ⟶ Y) :
    Nonempty (X ⟶ D.simplex) ↔ Nonempty (Y ⟶ D.simplex) := by
  refine ⟨fun ⟨g⟩ => ?_, fun ⟨g⟩ => ⟨f ≫ g⟩⟩
  let Z := Y.2.comap f.1.1
  let f' : X.2.simplex ⟶ Z.simplex :=
    ⟨(id, f.1.2), f.2.trans (OpenClosedFamily.isIso_of_eq Z.comap_id.symm)⟩
  obtain ⟨g', -, -⟩ := ModuliSimplex.exists_comp_eq_id f' rfl
  have hY (p : Y.2.carrier) : IsExceptional p := by
    have b : ExtendedSimplex X.1 := Classical.arbitrary _
    obtain ⟨q, rfl⟩ := f.2.surjective b p
    exact (f.2.isExceptional_iff b).2 ((g.2.isExceptional_iff b).1 (hD _))
  let a : Y ⟶ Z.simplex := ⟨(fun _ => 0, fun _ p => p), (isIso_comap_const (f.1.1 0) hY).trans
    (OpenClosedFamily.isIso_of_eq (Y.2.comap_comp f.1.1 fun _ => 0))⟩
  exact ⟨a ≫ g' ≫ g⟩

/-- The local system that is `M` on the surfaces isomorphic to `D` and zero on the others. -/
def pointSystem (M : GradedObject ℤ (ModuleCat.{u} K))
    {D : OpenClosedFamily (noBoundary L) (noBoundary L) 0}
    (hD : ∀ p : D.carrier, IsExceptional p) :
    LocalSystem K (noBoundary L) (noBoundary L) :=
  have h {X Y : ModuliSimplex (noBoundary L) _} (f : X ⟶ Y) (e : ℤ) :
      (⨆ _ : Nonempty (Y ⟶ D.simplex), (⊤ : Submodule K (M e))) =
        ⨆ _ : Nonempty (X ⟶ D.simplex), ⊤ := by rw [nonempty_hom hD f]
  ⟨{  obj X e := .of K (⨆ _ : Nonempty (X.unop ⟶ D.simplex), ⊤ : Submodule K (M e))
      map f e := ModuleCat.ofHom (Submodule.inclusion (h f.unop e).le) },
    fun f e => (LinearEquiv.ofEq _ _ (h f e)).bijective⟩

/-- The moduli of a disc or annulus `D` without ends are a point: the boundary map on chains with
coefficients `M` there is zero, and the chains of degree `e` are the elements of `M` of degree `e`.
-/
theorem existsUnique_simplex_eq (M : GradedObject ℤ (ModuleCat.{u} K))
    {D : OpenClosedFamily (noBoundary L) (noBoundary L) 0}
    (hD : ∀ p : D.carrier, IsExceptional p) :
    (∀ c, (moduliComplex K _ _).d (pointSystem M hD) c = 0) ∧
      ∀ e, ∀ c ∈ (moduliComplex K _ _).deg (pointSystem M hD) e, ∃! m : M e,
        simplex (E := pointSystem M hD) ⟨D, m, Submodule.mem_iSup_of_mem ⟨𝟙 _⟩ trivial⟩ = c := by
  let E := pointSystem M hD
  have h0 {n e} (x : TwistedSimplex E n e) (hx : ¬ Nonempty (x.1.simplex ⟶ D.simplex)) :
      simplex x = 0 := by
    obtain ⟨X, s⟩ := x
    obtain rfl : s = 0 := Subtype.ext ((Submodule.mem_bot K).1 (SetLike.le_def.1
      (iSup_neg (f := fun _ => (⊤ : Submodule K (M e))) hx).le s.2))
    exact TwistedSimplex.surfaceChain_zero X
  have h1 {n e} (x : TwistedSimplex E (n + 1) e) : simplex x = 0 := by
    by_cases hx : Nonempty (x.1.simplex ⟶ D.simplex)
    · obtain ⟨g⟩ := hx
      have b : ExtendedSimplex (n + 1) := Classical.arbitrary _
      exact simplex_eq_zero_of_isExceptional fun p => (g.2.isExceptional_iff b).1 (hD _)
    · exact h0 x hx
  refine ⟨fun c => LinearMap.congr_fun (f := SurfaceChains.boundary E) (g := 0)
    (SurfaceChains.hom_ext fun {n _} x => ?_) c, fun e c hc => ?_⟩
  · cases n with
    | zero => exact SurfaceChains.boundary_surfaceChain x
    | succ => exact (congrArg _ (h1 x)).trans (map_zero _)
  let φ := SurfaceChains.ofSection E e D
  have hφ : LinearMap.ker φ = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun m hm => Subtype.ext (by_contra fun h => ?_)
    obtain ⟨v, hv⟩ := Module.Projective.exists_dual_ne_zero K (x := m.1) h
    let w (e' : ℤ) : M e' →ₗ[K] K := if h : e' = e then h ▸ v else 0
    have hw : w e = v := dif_pos rfl
    exact SurfaceChains.boundary_ne_surfaceChain_of_map (E := E)
      (v := fun _ e => w e ∘ₗ Submodule.subtype _) (fun _ _ _ => rfl) (x := ⟨D, m⟩)
      (fun h => hv ((LinearMap.congr_fun hw _).symm.trans h)) 0 ((map_zero _).trans hm.symm)
  suffices h : c ∈ LinearMap.range φ by
    obtain ⟨m, rfl⟩ := h
    exact ⟨m.1, rfl, fun m' h => congrArg Subtype.val (LinearMap.ker_eq_bot.1 hφ h)⟩
  refine SurfaceChains.map_mem_of_mem_ofDegree .id _ (fun {n e'} x he => ?_) hc
  cases n with
  | zero =>
    obtain rfl : e' = e := by simpa using he
    by_cases hx : Nonempty (x.1.simplex ⟶ D.simplex)
    · obtain ⟨f⟩ := hx
      obtain ⟨t, ht⟩ := (E.2 f e').2 x.2
      exact ⟨t, (SurfaceChains.surfaceChain_eq_of_isIso
        ⟨f, Subsingleton.elim (α := Fin 1 → Fin 1) _ _, ht⟩).symm⟩
    · exact ⟨0, (map_zero φ).trans (h0 x hx).symm⟩
  | succ => exact ⟨0, (map_zero φ).trans (h1 x).symm⟩

/-- The closed unit disc is such a surface. -/
theorem exists_disc (L : Type u) [Nonempty L] :
    ∃ D : OpenClosedFamily (noBoundary L) (noBoundary L) 0, ∀ p : D.carrier, IsExceptional p :=
  (exists_isExceptional L 0).elim fun D h =>
    ⟨D.toOpenClosed (α := OpenBoundary.empty L) (β := OpenBoundary.empty L), h.2⟩

/-- The chains are the direct limit of the sections over the simplices: linear functions of sections
that respect isomorphisms and vanish on degenerate families are a unique map of chains. -/
theorem existsUnique_hom {M : Type*} [AddCommGroup M] [Module K M]
    (v : ∀ {n : ℕ} (e : ℤ) (X : OpenClosedFamily α β n), E.1.obj (.op X.simplex) e →ₗ[K] M)
    (h : ∀ {n} {X Y : OpenClosedFamily α β n} (f : X.simplex ⟶ Y.simplex) (e t), f.1.1 = id →
      v e X (E.1.map f.op e t) = v e Y t)
    (h0 : ∀ {n} (i : Fin (n + 1)) (X : OpenClosedFamily α β n) (e s),
      v e (X.comap i.predAbove) s = 0) :
    ∃! f : (moduliComplex K α β).obj E →ₗ[K] M,
      ∀ {n e} (X : OpenClosedFamily α β n) s, f (simplex ⟨X, s⟩) = v e X s :=
  ⟨SurfaceChains.liftSections v h h0, SurfaceChains.liftSections_ofSection, fun _ hg =>
    SurfaceChains.hom_ext_ofSection fun X s =>
      (hg X s).trans (SurfaceChains.liftSections_ofSection X s).symm⟩

/-- `f` is the map of chains that a map `φ` of coefficients induces. -/
def IsInduced (φ : E.1 ⟶ F.1)
    (f : (moduliComplex K α β).obj E →ₗ[K] (moduliComplex K α β).obj F) : Prop :=
  (∀ {n e} (x : TwistedSimplex E n e), f (simplex x) = simplex ⟨x.1, φ.app _ e x.2⟩) ∧
    ∀ c, f ((moduliComplex K α β).d E c) = (moduliComplex K α β).d F (f c)

/-- The automorphisms of each surface act on the values of `F` through finitely many maps. -/
def ActsFinitely (F : LocalSystem K α β) : Prop :=
  ∀ {n} (X : OpenClosedFamily α β n) (e : ℤ), {T : F.1.obj (.op X.simplex) e →ₗ[K] _ |
    ∃ f : X.simplex ⟶ X.simplex, f.1.1 = id ∧ (F.1.map f.op e).hom = T}.Finite

/-- A short exact sequence of local systems gives a short exact sequence of complexes, if the
automorphisms of surfaces act through finite sets of maps. -/
theorem exists_shortExact {φ : E.1 ⟶ F.1} {ψ : F.1 ⟶ G.1} (hF : ActsFinitely F)
    (hφ : ∀ X e, Injective (φ.app X e)) (h : ∀ X e, Exact (φ.app X e) (ψ.app X e))
    (hψ : ∀ X e, Surjective (ψ.app X e)) :
    ∃ f g, IsInduced φ f ∧ IsInduced ψ g ∧ Injective f ∧ Exact f g ∧ Surjective g :=
  ⟨SurfaceChains.map φ, SurfaceChains.map ψ,
    ⟨fun _ => SurfaceChains.map_ofSection φ _ _, SurfaceChains.map_boundary φ⟩,
    ⟨fun _ => SurfaceChains.map_ofSection ψ _ _, SurfaceChains.map_boundary ψ⟩,
    SurfaceChains.injective_map hφ hF, SurfaceChains.exact_map h hψ, SurfaceChains.surjective_map hψ⟩

end LocalSystems

section Determinants

variable {α β : OpenBoundary L}

/-- The degree of a family with simply connected surfaces. -/
theorem simplex_mem_deg_det (x : TwistedSimplex (det K d α β) n e)
    [SimplyConnectedSpace x.1.carrier] :
    simplex x ∈ (moduliComplex K _ _).deg (det K d α β) (n + d * (1 - β.1.numOpen)) :=
  SurfaceChains.surfaceChain_mem_of_simplyConnected x

omit [CharZero K] in
/-- Automorphisms of surfaces act on the powers of the determinant lines by signs. -/
theorem actsFinitely_det : ActsFinitely (det K d α β) := fun X e =>
  (finite_setOf_detSystem_map d X.simplex e).subset fun _ ⟨f, _, h⟩ => ⟨f, h⟩

/-- The chain of a disc with at most one outgoing boundary is no boundary. -/
theorem d_ne_disc {x : TwistedSimplex (det K d α β) 0 e} [SimplyConnectedSpace x.1.carrier]
    (hβ : β.1.numOpen ≤ 1) (hx : x.2 ≠ 0) (c) :
    (moduliComplex K _ _).d (det K d α β) c ≠ simplex x :=
  SurfaceChains.boundary_ne_surfaceChain_of_simplyConnected hβ hx c

/-- With even powers as coefficients, the chain of a surface is no boundary. -/
theorem d_ne_simplex_of_even (hd : Even d) {x : TwistedSimplex (det K d α β) 0 e} (hx : x.2 ≠ 0)
    (c) : (moduliComplex K _ _).d (det K d α β) c ≠ simplex x :=
  SurfaceChains.boundary_ne_surfaceChain_of_even hd hx c

/-- Two equal discs have sections that are not zero.  If `d` is odd, the exchange of the discs
reverses the sections, so their chains are zero. -/
theorem exists_simplex_eq_zero [Nonempty L] (hd : Odd d) :
    ∃ x : TwistedSimplex (det K d (noBoundaries L) (noBoundaries L)) 0 (2 * d),
      x.2 ≠ 0 ∧ simplex x = 0 := by
  obtain ⟨X, f, ⟨φ⟩, h⟩ := exists_map_eq_negOnePow K d L
  let s : (det K d (noBoundaries L) (noBoundaries L)).1.obj (.op X.simplex) (2 * d) := φ.symm 1
  refine ⟨⟨X, s⟩, φ.symm.map_ne_zero_iff.2 one_ne_zero, ?_⟩
  have h1 : surfaceChain ⟨X, s⟩ = surfaceChain ⟨X, (-1 : K) • s⟩ :=
    SurfaceChains.surfaceChain_eq_of_isIso ⟨f, funext fun _ => Subsingleton.elim (α := Fin 1) _ _,
      (h _ _).trans (by
        rw [Int.negOnePow_odd _ hd]
        exact (neg_one_smul ℤ _).trans ((congrArg _ (neg_one_smul K s)).trans (neg_neg s)))⟩
  rw [TwistedSimplex.surfaceChain_smul, neg_one_smul] at h1
  exact (smul_eq_zero.1 ((two_smul K _).trans (eq_neg_iff_add_eq_zero.1 h1))).resolve_left
    two_ne_zero

/-- Strips of different lengths are different, but differ by a boundary. -/
theorem exists_d_eq_sub (hα : α.1.numOpen ≠ 0) :
    ∃ (x y : TwistedSimplex (det K d α α) 0 0) (c : _), simplex x ≠ simplex y ∧
      (moduliComplex K _ _).d (det K d α α) c = simplex x - simplex y := by
  obtain ⟨x, hx, hl⟩ := exists_isLongStrip K d α
  refine ⟨_, _, simplex x, fun h => ?_, d_simplex x⟩
  exact SurfaceChains.surfaceChain_ne_strips hx hl ⟨0, Nat.pos_of_ne_zero hα⟩
    (h.trans (SurfaceChains.surfaceChain_eq_strips hx))

end Determinants

end StatementNotions.OpenModuli.ModuliComplexSanity

end
