import Canon.AlgebraicGeometry.Perverse.SingularSupport.Betti.Duality
import Canon.AlgebraicGeometry.Perverse.SingularSupport.Betti.Duality.Sanity
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Module.Projective
import Mathlib.CategoryTheory.GradedObject
import Mathlib.CategoryTheory.Limits.Pi
import Mathlib.CategoryTheory.Pi.Monoidal
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.TensorProduct.Finite

universe u

open CategoryTheory MonoidalCategory Opposite
open Limits AlgebraicGeometry Pretriangulated

noncomputable section

namespace RT.Witnesses.AlgebraicGeometry.Perverse.SingularSupport.Betti.Duality

/-- The category of vector spaces over `ℚ`. -/
abbrev Q : Type 1 :=
  ModuleCat.{0} ℚ

/-- Shift data in which every `⟦n⟧` is the identity functor. -/
def trivialShiftCore (D : Type*) [Category D] :
    ShiftMkCore D ℤ where
  F := fun _ => 𝟭 D
  zero := Iso.refl _
  add := fun _ _ => Iso.refl _

/-- The `HasShift` structure given by the identity shifts. -/
abbrev trivShift (D : Type*) [Category D] : HasShift D ℤ :=
  hasShiftMk D ℤ (trivialShiftCore D)

instance : HasShift Q ℤ :=
  trivShift Q

instance (J : Type) : HasShift (J → Q) ℤ :=
  trivShift (J → Q)

/-- Any functor is compatible with the identity shifts on source and target. -/
def trivCommShift {D E : Type*} [Category D] [Category E] (G : D ⥤ E) :
    @Functor.CommShift D E _ _ G ℤ _ (trivShift D) (trivShift E) :=
  letI := trivShift D
  letI := trivShift E
  { commShiftIso := fun _ => Iso.refl _
    commShiftIso_zero := by
      ext V
      simp [trivialShiftCore, ShiftMkCore.shiftFunctorZero_eq,
        Functor.CommShift.isoZero_hom_app]
      erw [G.map_id, Category.comp_id]
    commShiftIso_add := fun _ _ => by
      ext V
      simp [trivialShiftCore, shiftFunctorAdd'_eq_shiftFunctorAdd,
        ShiftMkCore.shiftFunctorAdd_eq, Functor.CommShift.isoAdd',
        Functor.CommShift.isoAdd]
      all_goals
        change 𝟙 _ = G.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
        rw [G.map_id]
        simp }

instance (J : Type) : Preadditive (J → Q) where
  homGroup V W := inferInstanceAs (AddCommGroup (∀ j, V j ⟶ W j))
  add_comp _ _ _ s t v := funext fun j => Preadditive.add_comp _ _ _ (s j) (t j) (v j)
  comp_add _ _ _ s t v := funext fun j => Preadditive.comp_add _ _ _ (s j) (t j) (v j)

instance (J : Type) : HasZeroObject (J → Q) :=
  inferInstanceAs (HasZeroObject (GradedObject J Q))

instance (k : ℤ) : (shiftFunctor Q k).Additive :=
  inferInstanceAs (𝟭 Q).Additive

instance (J : Type) (k : ℤ) : (shiftFunctor (J → Q) k).Additive :=
  inferInstanceAs (𝟭 (J → Q)).Additive

/-- A family of vector spaces all of whose members vanish is a zero object. -/
theorem isZero_pi {J : Type} {V : J → Q} (hV : ∀ j, IsZero (V j)) : IsZero V :=
  (IsZero.iff_id_eq_zero V).2
    (funext fun j => (IsZero.iff_id_eq_zero (V j)).1 (hV j))

/-- Each member of a zero family is a zero vector space. -/
theorem isZero_apply {J : Type} {V : J → Q} (hV : IsZero V) (j : J) : IsZero (V j) := by
  have idZero := (IsZero.iff_id_eq_zero V).1 hV
  refine (IsZero.iff_id_eq_zero (V j)).2 ?_
  exact congrFun idZero j

/-- The sequence `A → B → C` of vector spaces is exact at `B`. -/
def Ex {U V W : Q} (a : U ⟶ V) (b : V ⟶ W) : Prop :=
  Function.Exact a.hom b.hom

/-- Exactness transfers backwards along a commutative ladder whose rungs are isomorphisms. -/
theorem ex_of_iso {U V W U' V' W' : Q} {p : U ⟶ V} {q : V ⟶ W} {p' : U' ⟶ V'}
    {q' : V' ⟶ W'} (α : U ⟶ U') (β : V ⟶ V') (γ : W ⟶ W')
    [IsIso α] [IsIso β] [IsIso γ]
    (sqp : p ≫ β = α ≫ p') (sqq : q ≫ γ = β ≫ q') (ex' : Ex p' q') : Ex p q := by
  have cancel {S T : Q} (e : S ⟶ T) [IsIso e] (s : S) : (inv e).hom (e.hom s) = s :=
    congrArg (fun m => m.hom s) (IsIso.hom_inv_id e)
  have onp (u : U) : β.hom (p.hom u) = p'.hom (α.hom u) :=
    congrArg (fun m => m.hom u) sqp
  have onq (v : V) : γ.hom (q.hom v) = q'.hom (β.hom v) :=
    congrArg (fun m => m.hom v) sqq
  have onto (u' : U') : α.hom ((inv α).hom u') = u' :=
    congrArg (fun m => m.hom u') (IsIso.inv_hom_id α)
  intro v
  refine ⟨fun hv => ?_, ?_⟩
  · have hv' : q'.hom (β.hom v) = 0 := by
      rw [← onq, hv, map_zero]
    obtain ⟨u', hu'⟩ := (ex' (β.hom v)).1 hv'
    refine ⟨(inv α).hom u', ?_⟩
    calc p.hom ((inv α).hom u')
        = (inv β).hom (β.hom (p.hom ((inv α).hom u'))) := (cancel β _).symm
      _ = (inv β).hom (β.hom v) := by rw [onp, onto, hu']
      _ = v := cancel β v
  · rintro ⟨u, rfl⟩
    have dies : γ.hom (q.hom (p.hom u)) = 0 := by
      rw [onq, onp]
      exact (ex' _).2 ⟨_, rfl⟩
    calc q.hom (p.hom u)
        = (inv γ).hom (γ.hom (q.hom (p.hom u))) := (cancel γ _).symm
      _ = 0 := by rw [dies, map_zero]

/-- Replacing the first map by its negative does not affect exactness. -/
theorem ex_neg_left {U V W : Q} {p : U ⟶ V} {q : V ⟶ W} :
    Ex (-p) q ↔ Ex p q := by
  have sameRange (v : V) : v ∈ Set.range (-p).hom ↔ v ∈ Set.range p.hom := by
    refine ⟨?_, ?_⟩
    · rintro ⟨u, rfl⟩
      have flip : p.hom (-u) = -(p.hom u) := map_neg p.hom u
      exact ⟨-u, flip⟩
    · rintro ⟨u, rfl⟩
      refine ⟨-u, ?_⟩
      change -(p.hom (-u)) = p.hom u
      rw [map_neg, neg_neg]
  refine ⟨fun E v => ?_, fun E v => ?_⟩
  · exact (E v).trans (sameRange v)
  · exact (E v).trans (sameRange v).symm

/-- Replacing the second map by its negative does not affect exactness. -/
theorem ex_neg_right {U V W : Q} {p : U ⟶ V} {q : V ⟶ W} :
    Ex p (-q) ↔ Ex p q := by
  have sameKer (v : V) : (-q).hom v = 0 ↔ q.hom v = 0 := by
    change -(q.hom v) = 0 ↔ q.hom v = 0
    exact neg_eq_zero
  refine ⟨fun E v => ?_, fun E v => ?_⟩
  · exact (sameKer v).symm.trans (E v)
  · exact (sameKer v).trans (E v)

/-- A cone for `f : X → Y`: the sum of its cokernel and its kernel. -/
def coneQ {V W : Q} (a : V ⟶ W) : Q :=
  ModuleCat.of ℚ ((W ⧸ LinearMap.range a.hom) × LinearMap.ker a.hom)

/-- The projection of `Y` to the cokernel summand of the cone. -/
def coneQ₂ {V W : Q} (a : V ⟶ W) : W ⟶ coneQ a :=
  ModuleCat.ofHom (LinearMap.prod (LinearMap.range a.hom).mkQ 0)

/-- The map from the cone to `X` which includes the kernel summand. -/
def coneQ₃ {V W : Q} (a : V ⟶ W) : coneQ a ⟶ V :=
  ModuleCat.ofHom ((LinearMap.ker a.hom).subtype ∘ₗ LinearMap.snd _ _ _)

/-- Exactness of `X → Y → coker f ⊕ ker f → X` at all three vertices. -/
theorem coneQ_exact {V W : Q} (a : V ⟶ W) :
    Ex a (coneQ₂ a) ∧ Ex (coneQ₂ a) (coneQ₃ a) ∧ Ex (coneQ₃ a) a := by
  refine ⟨fun w => ?_, fun z => ?_, fun v => ?_⟩
  · change ((Submodule.Quotient.mk w : W ⧸ LinearMap.range a.hom),
      (0 : LinearMap.ker a.hom)) = 0 ↔ w ∈ Set.range a.hom
    rw [Prod.mk_eq_zero]
    rw [Submodule.Quotient.mk_eq_zero]
    simp
  · change ((z.2 : V) = 0 ↔ _)
    constructor
    · intro hz
      obtain ⟨w, hw⟩ := Submodule.mkQ_surjective _ z.1
      refine ⟨w, Prod.ext hw ?_⟩
      exact Subtype.ext hz.symm
    · rintro ⟨_, rfl⟩
      rfl
  · refine ⟨fun hv => ⟨(0, ⟨v, hv⟩), rfl⟩, ?_⟩
    rintro ⟨z, rfl⟩
    exact z.2.2

/-- The pointwise form of (TR3): a partial map between exact rows can be completed. Any map with
the right restriction to `range g` is corrected by a lift of its defect through `h'`. -/
theorem fill {A B C D E A' B' C' D' E' : Q} {p : A ⟶ B} {q : B ⟶ C} {r : C ⟶ D}
    {s : D ⟶ E} {p' : A' ⟶ B'} {q' : B' ⟶ C'} {r' : C' ⟶ D'} {s' : D' ⟶ E'}
    (α : A ⟶ A') (β : B ⟶ B') (δ : D ⟶ D') (ε : E ⟶ E')
    (exB : Ex p q) (exC : Ex q r) (exD : Ex r s)
    (exB' : Ex p' q') (exC' : Ex q' r') (exD' : Ex r' s')
    (comm₁ : p ≫ β = α ≫ p') (comm₂ : s ≫ ε = δ ≫ s') :
    ∃ γ : C ⟶ C', q ≫ γ = β ≫ q' ∧ r ≫ δ = γ ≫ r' := by
  -- every map has a linear quasi-inverse
  have quasi {S T : Q} (m : S ⟶ T) :
      ∃ t : T →ₗ[ℚ] S, ∀ x : S, m.hom (t (m.hom x)) = m.hom x := by
    obtain ⟨σ, hσ⟩ :=
      LinearMap.exists_rightInverse_of_surjective m.hom.rangeRestrict
        (LinearMap.range_rangeRestrict _)
    obtain ⟨N, hN⟩ := Submodule.exists_isCompl (LinearMap.range m.hom)
    refine ⟨LinearMap.ofIsCompl hN σ (0 : N →ₗ[ℚ] S), fun x => ?_⟩
    have restr : LinearMap.ofIsCompl hN σ (0 : N →ₗ[ℚ] S) (m.hom x) =
        σ ⟨m.hom x, ⟨x, rfl⟩⟩ :=
      LinearMap.ofIsCompl_apply_left hN ⟨m.hom x, ⟨x, rfl⟩⟩
    have lift : m.hom (σ ⟨m.hom x, ⟨x, rfl⟩⟩) = m.hom x :=
      congrArg Subtype.val (LinearMap.congr_fun hσ ⟨m.hom x, ⟨x, rfl⟩⟩)
    exact (congrArg (fun y => m.hom y) restr).trans lift
  obtain ⟨t, ht⟩ := quasi q
  obtain ⟨u, hu⟩ := quasi r'
  -- the hypotheses, on elements
  have onA (x : A) : β.hom (p.hom x) = p'.hom (α.hom x) :=
    congrArg (fun m => m.hom x) comm₁
  have onD (x : D) : ε.hom (s.hom x) = s'.hom (δ.hom x) :=
    congrArg (fun m => m.hom x) comm₂
  have rq (y : B) : r.hom (q.hom y) = 0 := (exC _).2 ⟨y, rfl⟩
  have rq' (y : B') : r'.hom (q'.hom y) = 0 := (exC' _).2 ⟨y, rfl⟩
  have sr (z : C) : s.hom (r.hom z) = 0 := (exD _).2 ⟨z, rfl⟩
  -- a first approximation, already correct on the range of `q`
  let γ₁ : C →ₗ[ℚ] C' := q'.hom ∘ₗ β.hom ∘ₗ t
  have hγ₁ (y : B) : γ₁ (q.hom y) = q'.hom (β.hom y) := by
    have inKer : q.hom (t (q.hom y) - y) = 0 := by
      rw [map_sub, ht, sub_self]
    obtain ⟨x, hx⟩ := (exB (t (q.hom y) - y)).1 inKer
    have killed : q'.hom (β.hom (t (q.hom y) - y)) = 0 := by
      rw [← hx, onA]
      exact (exB' _).2 ⟨_, rfl⟩
    rw [map_sub, map_sub] at killed
    exact sub_eq_zero.1 killed
  -- its defect, and the corrected map
  let d : C →ₗ[ℚ] D' := δ.hom ∘ₗ r.hom - r'.hom ∘ₗ γ₁
  have hd (z : C) : d z = δ.hom (r.hom z) - r'.hom (γ₁ z) := rfl
  let c : C →ₗ[ℚ] C' := γ₁ + u ∘ₗ d
  have hc (z : C) : c z = γ₁ z + u (d z) := rfl
  refine ⟨ModuleCat.ofHom c, ?_, ?_⟩
  · refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
    have noDefect : d (q.hom y) = 0 := by
      rw [hd, hγ₁, rq, rq', map_zero, sub_zero]
    change c (q.hom y) = q'.hom (β.hom y)
    rw [hc, noDefect, map_zero, add_zero, hγ₁]
  · refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
    change δ.hom (r.hom z) = r'.hom (c z)
    have inKer : s'.hom (δ.hom (r.hom z)) = 0 := by
      rw [← onD, sr, map_zero]
    obtain ⟨w, hw⟩ := (exD' (δ.hom (r.hom z))).1 inKer
    have dz : d z = r'.hom (w - γ₁ z) := by
      rw [hd, map_sub, hw]
    rw [hc, map_add, dz, hu, map_sub, hw, add_sub_cancel]

/-- The triangle `A → B → C → A` of vector spaces is exact at every vertex. -/
def ExTri {U V W : Q} (a : U ⟶ V) (b : V ⟶ W) (c : W ⟶ U) : Prop :=
  Ex a b ∧ Ex b c ∧ Ex c a

/-- Exactness of triangles is invariant under isomorphism. -/
theorem exTri_of_iso {U V W U' V' W' : Q} {p : U ⟶ V} {q : V ⟶ W} {r : W ⟶ U}
    {p' : U' ⟶ V'} {q' : V' ⟶ W'} {r' : W' ⟶ U'}
    (α : U ⟶ U') (β : V ⟶ V') (γ : W ⟶ W') [IsIso α] [IsIso β] [IsIso γ]
    (sqp : p ≫ β = α ≫ p') (sqq : q ≫ γ = β ≫ q') (sqr : r ≫ α = γ ≫ r')
    (tri : ExTri p' q' r') : ExTri p q r :=
  ⟨ex_of_iso α β γ sqp sqq tri.1,
    ex_of_iso β γ α sqq sqr tri.2.1,
    ex_of_iso γ α β sqr sqp tri.2.2⟩

/-- The triangle on an identity map, with zero third vertex, is exact. -/
theorem exTri_contractible (V O : Q) (hO : IsZero O) (b : V ⟶ O) (c : O ⟶ V) :
    ExTri (𝟙 V) b c := by
  have allZero (o : O) : o = 0 :=
    congrArg (fun m => m.hom o) (hO.eq_of_src (𝟙 O) 0)
  refine ⟨fun v => ?_, fun o => ?_, fun v => ?_⟩
  · exact ⟨fun _ => ⟨v, rfl⟩, fun _ => allZero _⟩
  · refine ⟨fun _ => ⟨0, (allZero _).trans (allZero _).symm⟩, fun _ => ?_⟩
    rw [allZero o]
    exact map_zero c.hom
  · refine ⟨fun hv => ⟨0, ?_⟩, ?_⟩
    · rw [map_zero]
      exact hv.symm
    · rintro ⟨o, ho⟩
      change v = 0
      calc v = c.hom o := ho.symm
        _ = c.hom 0 := by rw [allZero o]
        _ = 0 := map_zero c.hom

/-- A triangle is exact precisely when its rotation is. -/
theorem exTri_rotate_iff {U V W : Q} (a : U ⟶ V) (b : V ⟶ W) (c : W ⟶ U) :
    ExTri a b c ↔ ExTri b c (-a) :=
  ⟨fun tri => ⟨tri.2.1, ex_neg_right.2 tri.2.2, ex_neg_left.2 tri.1⟩,
    fun tri => ⟨ex_neg_left.1 tri.2.2, tri.1, ex_neg_right.1 tri.2.1⟩⟩

instance : Pretriangulated Q where
  distinguishedTriangles := {R | ExTri R.mor₁ R.mor₂ R.mor₃}
  isomorphic_distinguished R hR R' φ := by
    have iso₁ : IsIso φ.hom.hom₁ :=
      inferInstanceAs (IsIso (Triangle.π₁.mapIso φ).hom)
    have iso₂ : IsIso φ.hom.hom₂ :=
      inferInstanceAs (IsIso (Triangle.π₂.mapIso φ).hom)
    have iso₃ : IsIso φ.hom.hom₃ :=
      inferInstanceAs (IsIso (Triangle.π₃.mapIso φ).hom)
    exact exTri_of_iso φ.hom.hom₁ φ.hom.hom₂ φ.hom.hom₃
      φ.hom.comm₁ φ.hom.comm₂ φ.hom.comm₃ hR
  contractible_distinguished V :=
    exTri_contractible V _ (isZero_zero Q) _ _
  distinguished_cocone_triangle a :=
    ⟨coneQ a, coneQ₂ a, coneQ₃ a, coneQ_exact a⟩
  rotate_distinguished_triangle R :=
    exTri_rotate_iff R.mor₁ R.mor₂ R.mor₃
  complete_distinguished_triangle_morphism R R' hR hR' α β sq :=
    fill α β α β hR.1 hR.2.1 hR.2.2 hR'.1 hR'.2.1 hR'.2.2 sq sq

instance (J : Type) : Pretriangulated (J → Q) where
  distinguishedTriangles := {R | ∀ j, ExTri (R.mor₁ j) (R.mor₂ j) (R.mor₃ j)}
  isomorphic_distinguished R hR R' φ j := by
    have iso₁ : IsIso (φ.hom.hom₁ j) :=
      inferInstanceAs (IsIso ((Triangle.π₁.mapIso φ).hom j))
    have iso₂ : IsIso (φ.hom.hom₂ j) :=
      inferInstanceAs (IsIso ((Triangle.π₂.mapIso φ).hom j))
    have iso₃ : IsIso (φ.hom.hom₃ j) :=
      inferInstanceAs (IsIso ((Triangle.π₃.mapIso φ).hom j))
    exact exTri_of_iso (φ.hom.hom₁ j) (φ.hom.hom₂ j) (φ.hom.hom₃ j)
      (congrFun φ.hom.comm₁ j) (congrFun φ.hom.comm₂ j) (congrFun φ.hom.comm₃ j) (hR j)
  contractible_distinguished V j :=
    exTri_contractible (V j) _ (isZero_apply (isZero_zero _) j) _ _
  distinguished_cocone_triangle a :=
    ⟨fun j => coneQ (a j), fun j => coneQ₂ (a j), fun j => coneQ₃ (a j),
      fun j => coneQ_exact (a j)⟩
  rotate_distinguished_triangle R :=
    ⟨fun tri j => (exTri_rotate_iff _ _ _).1 (tri j),
      fun tri j => (exTri_rotate_iff _ _ _).2 (tri j)⟩
  complete_distinguished_triangle_morphism R R' hR hR' α β sq := by
    have each (j : J) : ∃ γ : R.obj₃ j ⟶ R'.obj₃ j,
        R.mor₂ j ≫ γ = β j ≫ R'.mor₂ j ∧ R.mor₃ j ≫ α j = γ ≫ R'.mor₃ j :=
      fill (α j) (β j) (α j) (β j) (hR j).1 (hR j).2.1 (hR j).2.2
        (hR' j).1 (hR' j).2.1 (hR' j).2.2 (congrFun sq j) (congrFun sq j)
    choose γ hγ using each
    refine ⟨γ, ?_, ?_⟩
    · exact funext fun j => (hγ j).1
    · exact funext fun j => (hγ j).2

/-- Tensoring on the right with `W` keeps triangles exact, as `W` is flat over `ℚ`. -/
theorem exTri_whiskerRight {U V W : Q} {a : U ⟶ V} {b : V ⟶ W} {c : W ⟶ U}
    (tri : ExTri a b c) (M : Q) : ExTri (a ▷ M) (b ▷ M) (c ▷ M) :=
  ⟨Module.Flat.rTensor_exact M tri.1,
    Module.Flat.rTensor_exact M tri.2.1,
    Module.Flat.rTensor_exact M tri.2.2⟩

/-- Tensoring on the left with `W` keeps triangles exact, as `W` is flat over `ℚ`. -/
theorem exTri_whiskerLeft {U V W : Q} {a : U ⟶ V} {b : V ⟶ W} {c : W ⟶ U}
    (tri : ExTri a b c) (M : Q) : ExTri (M ◁ a) (M ◁ b) (M ◁ c) :=
  ⟨Module.Flat.lTensor_exact M tri.1,
    Module.Flat.lTensor_exact M tri.2.1,
    Module.Flat.lTensor_exact M tri.2.2⟩

/-- A family of linear maps `A j → B j` induces a map between the products. -/
def piMapQ {K : Type} {V W : K → Q} (a : ∀ k, V k ⟶ W k) :
    ModuleCat.of ℚ (∀ k, V k) ⟶ ModuleCat.of ℚ (∀ k, W k) :=
  ModuleCat.ofHom (LinearMap.pi fun k => (a k).hom ∘ₗ LinearMap.proj k)

/-- Exactness is inherited by products, factor by factor. -/
theorem ex_piMapQ {K : Type} {U V W : K → Q} {a : ∀ k, U k ⟶ V k}
    {b : ∀ k, V k ⟶ W k} (ex : ∀ k, Ex (a k) (b k)) :
    Ex (piMapQ a) (piMapQ b) := by
  intro v
  constructor
  · intro hv
    have vanish (k : K) : (b k).hom (v k) = 0 := congrFun hv k
    have lifts (k : K) : ∃ u, (a k).hom u = v k := (ex k (v k)).1 (vanish k)
    choose u hu using lifts
    exact ⟨u, funext hu⟩
  · rintro ⟨u, rfl⟩
    exact funext fun k => (ex k _).2 ⟨u k, rfl⟩

/-- The isomorphisms `⨁ ≅ ∏` carry `⨁ f` to `∏ f`. -/
theorem biproduct_map_comp_iso {K : Type} [Finite K] {V W : K → Q}
    (a : ∀ k, V k ⟶ W k) :
    biproduct.map a ≫ (ModuleCat.biproductIsoPi W).hom =
      (ModuleCat.biproductIsoPi V).hom ≫ piMapQ a := by
  have onInv : (ModuleCat.biproductIsoPi V).inv ≫ biproduct.map a =
      piMapQ a ≫ (ModuleCat.biproductIsoPi W).inv := by
    refine biproduct.hom_ext _ _ fun k => ?_
    rw [Category.assoc, biproduct.map_π]
    rw [← Category.assoc, ModuleCat.biproductIsoPi_inv_comp_π]
    rw [Category.assoc, ModuleCat.biproductIsoPi_inv_comp_π]
    rfl
  have solved := (Iso.inv_comp_eq _).1 onInv
  rw [solved]
  simp

/-- Exactness is inherited by finite direct sums, by comparison with the product. -/
theorem ex_biproduct_map {K : Type} [Finite K] {U V W : K → Q}
    {a : ∀ k, U k ⟶ V k} {b : ∀ k, V k ⟶ W k} (ex : ∀ k, Ex (a k) (b k)) :
    Ex (biproduct.map a) (biproduct.map b) := by
  have onPi : Ex (piMapQ a) (piMapQ b) := ex_piMapQ ex
  exact ex_of_iso (ModuleCat.biproductIsoPi U).hom (ModuleCat.biproductIsoPi V).hom
    (ModuleCat.biproductIsoPi W).hom (biproduct_map_comp_iso a) (biproduct_map_comp_iso b) onPi

/-- Finite direct sums of exact triangles are again exact triangles. -/
theorem exTri_biproduct_map {K : Type} [Finite K] {U V W : K → Q}
    {a : ∀ k, U k ⟶ V k} {b : ∀ k, V k ⟶ W k} {c : ∀ k, W k ⟶ U k}
    (tri : ∀ k, ExTri (a k) (b k) (c k)) :
    ExTri (biproduct.map a) (biproduct.map b) (biproduct.map c) :=
  ⟨ex_biproduct_map fun k => (tri k).1,
    ex_biproduct_map fun k => (tri k).2.1,
    ex_biproduct_map fun k => (tri k).2.2⟩

/-- Composing the last map with an identity keeps a triangle exact. -/
theorem exTri_comp_id {U V W : Q} {a : U ⟶ V} {b : V ⟶ W} {c : W ⟶ U}
    (tri : ExTri a b c) : ExTri a b (c ≫ 𝟙 U) := by
  rwa [Category.comp_id]

/-- Criterion for a functor `(I → Q) ⥤ (J → Q)` to be triangulated for the trivial
shifts: the image of every distinguished triangle is exact at each stalk. -/
theorem isTriangulated_of {K L : Type} (Φ : (K → Q) ⥤ (L → Q))
    (pres : ∀ R : Triangle (K → Q), R ∈ distTriang (K → Q) →
      ∀ l, ExTri (Φ.map R.mor₁ l) (Φ.map R.mor₂ l) (Φ.map R.mor₃ l)) :
    letI := trivCommShift Φ
    Φ.IsTriangulated :=
  letI := trivCommShift Φ
  ⟨fun R hR l => exTri_comp_id (pres R hR l)⟩

/-- The same criterion for a functor `Q ⥤ (J → Q)`, whose source is the category of
vector spaces. -/
theorem isTriangulated_of_Q {L : Type} (Φ : Q ⥤ (L → Q))
    (pres : ∀ R : Triangle Q, R ∈ distTriang Q →
      ∀ l, ExTri (Φ.map R.mor₁ l) (Φ.map R.mor₂ l) (Φ.map R.mor₃ l)) :
    letI := trivCommShift Φ
    Φ.IsTriangulated :=
  letI := trivCommShift Φ
  ⟨fun R hR l => exTri_comp_id (pres R hR l)⟩

/-- The same criterion for a functor `(I → Q) ⥤ Q`, whose target is the category of
vector spaces. -/
theorem isTriangulated_to_Q {K : Type} (Φ : (K → Q) ⥤ Q)
    (pres : ∀ R : Triangle (K → Q), R ∈ distTriang (K → Q) →
      ExTri (Φ.map R.mor₁) (Φ.map R.mor₂) (Φ.map R.mor₃)) :
    letI := trivCommShift Φ
    Φ.IsTriangulated :=
  letI := trivCommShift Φ
  ⟨fun R hR => exTri_comp_id (pres R hR)⟩

/-- A family of isomorphisms `X i ≅ Y i` assembles to an isomorphism in `I → C`. -/
@[simps]
def piIso {K : Type} {D : Type*} [Category D] {V W : K → D}
    (isos : ∀ k, V k ≅ W k) : V ≅ W where
  hom k := (isos k).hom
  inv k := (isos k).inv
  hom_inv_id := funext fun k => (isos k).hom_inv_id
  inv_hom_id := funext fun k => (isos k).inv_hom_id

/-- `Q` acts on `I → Q` by tensoring every stalk, `(W · F)_i = W ⊗ F_i`. -/
@[simps]
instance piAction (K : Type) : MonoidalLeftAction Q (K → Q) where
  actionObj V F k := V ⊗ F k
  actionHomLeft a F k := a ▷ F k
  actionHomRight V _ _ b k := V ◁ b k
  actionHom a b k := a ⊗ₘ b k
  actionAssocIso V V' F := piIso fun k => α_ V V' (F k)
  actionUnitIso F := piIso fun k => λ_ (F k)
  actionHom_def _ _ := by
    funext k
    exact tensorHom_def _ _
  actionHomRight_id _ _ := by
    funext k
    exact whiskerLeft_id _ _
  id_actionHomLeft _ _ := by
    funext k
    exact id_whiskerRight _ _
  actionHom_comp _ _ _ _ := by
    funext k
    simp
  actionAssocIso_hom_naturality _ _ _ := by
    funext k
    simp
  actionUnitIso_hom_naturality _ := by
    funext k
    simp
  whiskerLeft_actionHomLeft := by
    intros
    funext k
    simp
  whiskerRight_actionHomLeft := by
    intros
    funext k
    simp
  associator_actionHom := by
    intros
    funext k
    simp
  leftUnitor_actionHom := by
    intros
    funext k
    simp
  rightUnitor_actionHom := by
    intros
    funext k
    simp

variable {S : Type} [Fintype S]
variable [DecidableEq S]

/-- The functor `Q → (S → Q)` of constant sheaves, which is both `π^*` and `π^!`. -/
@[simps]
def constF (K : Type) : Q ⥤ (K → Q) where
  obj V _ := V
  map a _ := a

/-- The direct sum of the stalks, `(S → Q) → Q`, which is both `π_*` and `π_!`. -/
@[simps]
def sumF (K : Type) [Fintype K] : (K → Q) ⥤ Q where
  obj F := ⨁ F
  map a := biproduct.map a
  map_id _ := by
    refine biproduct.hom_ext _ _ fun k => ?_
    simp
  map_comp _ _ := by
    refine biproduct.hom_ext _ _ fun k => ?_
    simp

/-- The direct sum is left adjoint to the constant sheaf functor. -/
def sumConstAdj (K : Type) [Fintype K] : sumF K ⊣ constF K :=
  Adjunction.mkOfHomEquiv
    { homEquiv F V :=
        { toFun b k := biproduct.ι F k ≫ b
          invFun a := biproduct.desc a
          left_inv b := biproduct.hom_ext' _ _ fun _ => biproduct.ι_desc _ _
          right_inv a := funext fun _ => biproduct.ι_desc _ _ }
      homEquiv_naturality_left_symm := fun {E F V} p a => by
        refine biproduct.hom_ext' _ _ fun k => ?_
        show biproduct.ι E k ≫ biproduct.desc (fun i => p i ≫ a i) =
          biproduct.ι E k ≫ biproduct.map p ≫ biproduct.desc a
        erw [biproduct.ι_desc]
        erw [biproduct.ι_map_assoc, biproduct.ι_desc]
      homEquiv_naturality_right := fun {F V V'} b q => by
        funext k
        show biproduct.ι F k ≫ (b ≫ q) = (biproduct.ι F k ≫ b) ≫ q
        exact Eq.symm (Category.assoc _ _ _) }

/-- The direct sum is also right adjoint to the constant sheaf functor. -/
def constSumAdj (K : Type) [Fintype K] : constF K ⊣ sumF K :=
  Adjunction.mkOfHomEquiv
    { homEquiv V F :=
        { toFun a := biproduct.lift a
          invFun b k := b ≫ biproduct.π F k
          left_inv a := funext fun _ => biproduct.lift_π _ _
          right_inv b := biproduct.hom_ext _ _ fun _ => biproduct.lift_π _ _ }
      homEquiv_naturality_left_symm := fun {V' V F} p b => by
        funext k
        show (p ≫ b) ≫ biproduct.π F k = p ≫ b ≫ biproduct.π F k
        exact Category.assoc _ _ _
      homEquiv_naturality_right := fun {V F E} a q => by
        refine biproduct.hom_ext _ _ fun k => ?_
        show biproduct.lift (fun i => a i ≫ q i) ≫ biproduct.π E k =
          (biproduct.lift a ≫ biproduct.map q) ≫ biproduct.π E k
        erw [biproduct.lift_π, Category.assoc]
        erw [biproduct.map_π, biproduct.lift_π_assoc] }

instance (K : Type) [Fintype K] : (constF K).IsRightAdjoint :=
  ⟨⟨sumF K, ⟨sumConstAdj K⟩⟩⟩

variable {T : Type} [Fintype T]

/-- Pushforward along `g : T → S`, summing over the fibres: `(g_! F)_s` is the direct
sum of the `F_t` with `g t = s`. Here `g_! = g_*`. -/
@[simps]
def push (φ : T → S) : (T → Q) ⥤ (S → Q) where
  obj F s := ⨁ fun u : {t // φ t = s} => F u.1
  map a s := biproduct.map fun u => a u.1
  map_id _ := by
    refine funext fun s => biproduct.hom_ext _ _ fun u => ?_
    simp
  map_comp _ _ := by
    refine funext fun s => biproduct.hom_ext _ _ fun u => ?_
    simp

/-- Pullback `g^*` along `g : T → S`, that is, reindexing of stalks. -/
abbrev pull (φ : T → S) : (S → Q) ⥤ (T → Q) :=
  Pi.comap (fun _ : S => Q) φ

/-- The adjunction between `g_!` (left) and `g^*` (right). -/
def pushPullAdj (φ : T → S) : push φ ⊣ pull φ :=
  Adjunction.mkOfHomEquiv
    { homEquiv F G :=
        { toFun b t := biproduct.ι (fun v : {v // φ v = φ t} => F v.1) ⟨t, rfl⟩ ≫ b (φ t)
          invFun a s := biproduct.desc fun v => a v.1 ≫ eqToHom (congrArg G v.2)
          left_inv b := funext fun s => biproduct.hom_ext' _ _ fun ⟨t, ht⟩ => by
            subst ht
            show biproduct.ι (fun v : {v // φ v = φ t} => F v.1) ⟨t, rfl⟩ ≫ _ =
              biproduct.ι (fun v : {v // φ v = φ t} => F v.1) ⟨t, rfl⟩ ≫ b (φ t)
            erw [biproduct.ι_desc]; simp
          right_inv a := funext fun t => by
            show biproduct.ι (fun v : {v // φ v = φ t} => F v.1) ⟨t, rfl⟩ ≫ _ = a t
            erw [biproduct.ι_desc]; simp }
      homEquiv_naturality_left_symm := fun {E F G} p a => by
        funext s
        refine biproduct.hom_ext' _ _ fun v => ?_
        show biproduct.ι _ v ≫ biproduct.desc (fun v => (p v.1 ≫ a v.1) ≫ eqToHom _) =
          biproduct.ι _ v ≫ biproduct.map (fun w => p w.1) ≫
            biproduct.desc (fun v => a v.1 ≫ eqToHom _)
        erw [biproduct.ι_desc, biproduct.ι_map_assoc]
        erw [biproduct.ι_desc, Category.assoc]
      homEquiv_naturality_right := fun {F G G'} b q => by
        funext t
        show _ ≫ (b (φ t) ≫ q (φ t)) = (_ ≫ b (φ t)) ≫ q (φ t)
        exact Eq.symm (Category.assoc _ _ _) }

/-- The adjunction between `g^*` (left) and `g_*` (right). -/
def pullPushAdj (φ : T → S) : pull φ ⊣ push φ :=
  Adjunction.mkOfHomEquiv
    { homEquiv G F :=
        { toFun a s := biproduct.lift fun v => eqToHom (congrArg G v.2.symm) ≫ a v.1
          invFun b t := b (φ t) ≫ biproduct.π (fun v : {v // φ v = φ t} => F v.1) ⟨t, rfl⟩
          left_inv a := funext fun t => by
            show _ ≫ biproduct.π (fun v : {v // φ v = φ t} => F v.1) ⟨t, rfl⟩ = a t
            erw [biproduct.lift_π]; simp
          right_inv b := funext fun s => biproduct.hom_ext _ _ fun ⟨t, ht⟩ => by
            subst ht
            show _ ≫ biproduct.π (fun v : {v // φ v = φ t} => F v.1) ⟨t, rfl⟩ =
              b (φ t) ≫ biproduct.π (fun v : {v // φ v = φ t} => F v.1) ⟨t, rfl⟩
            erw [biproduct.lift_π]; simp }
      homEquiv_naturality_left_symm := fun {G' G F} p b => by
        funext t
        show (p (φ t) ≫ b (φ t)) ≫ _ = p (φ t) ≫ (b (φ t) ≫ _)
        exact Category.assoc _ _ _
      homEquiv_naturality_right := fun {G F E} a q => by
        funext s
        refine biproduct.hom_ext _ _ fun v => ?_
        show biproduct.lift (fun v => eqToHom _ ≫ a v.1 ≫ q v.1) ≫ biproduct.π _ v =
          (biproduct.lift (fun v => eqToHom _ ≫ a v.1) ≫ biproduct.map (fun w => q w.1)) ≫
            biproduct.π _ v
        erw [biproduct.lift_π, Category.assoc]
        erw [biproduct.map_π, biproduct.lift_π_assoc]
        simp }

/-- The diagonal map of `S`, sending `s` to `(s, s)`. -/
abbrev diag (K : Type) : K → K × K := fun k => (k, k)

/-- The external product, with stalk `F₁ i ⊗ F₂ j` at `(i, j)`. -/
@[simps]
def boxF (K : Type) : (K → Q) ⥤ (K → Q) ⥤ (K × K → Q) where
  obj F₁ :=
    { obj F₂ x := F₁ x.1 ⊗ F₂ x.2
      map b x := F₁ x.1 ◁ b x.2
      map_id F₂ := funext fun (x : K × K) => whiskerLeft_id (F₁ x.1) (F₂ x.2)
      map_comp _ _ := funext fun (x : K × K) => whiskerLeft_comp (F₁ x.1) _ _ }
  map a :=
    { app F₂ x := a x.1 ▷ F₂ x.2
      naturality _ _ _ := funext fun x => by dsimp; exact whisker_exchange (a x.1) _ }
  map_id _ := by
    refine NatTrans.ext (funext fun F₂ => ?_)
    exact funext fun _ => id_whiskerRight _ _
  map_comp _ _ := by
    refine NatTrans.ext (funext fun F₂ => ?_)
    exact funext fun _ => comp_whiskerRight _ _ _

/-- Pullback along the exchange of the two factors of `S × S`. -/
abbrev swapF (K : Type) : (K × K → Q) ⥤ (K × K → Q) :=
  pull Prod.swap

/-- The chosen left adjoint `C·_c` of the constant sheaf functor is the direct sum. -/
def ccIso (K : Type) [Fintype K] : (constF K).leftAdjoint ≅ sumF K :=
  (Adjunction.ofIsRightAdjoint (constF K)).leftAdjointUniq (sumConstAdj K)

/-- The projection formula `⨁ (W ⊗ F) ≅ W ⊗ ⨁ F`, as an isomorphism of bifunctors. -/
def sumProj (K : Type) [Fintype K] :
    MonoidalLeftAction.curriedAction Q (K → Q) ⋙
        (Functor.whiskeringRight _ _ _).obj (sumF K) ≅
      curriedTensor Q ⋙ (Functor.whiskeringLeft _ _ _).obj (sumF K) :=
  NatIso.ofComponents (fun V => NatIso.ofComponents
    (fun F => ((tensorLeft V).mapBiproduct F).symm) (fun a => biproduct.hom_ext' _ _ fun k => by
      simp only [Functor.mapBiproduct_inv, Iso.symm_hom]
      erw [biproduct.ι_map_assoc]
      erw [biproduct.ι_desc, biproduct.ι_desc_assoc]
      show V ◁ a k ≫ V ◁ biproduct.ι _ k = V ◁ biproduct.ι _ k ≫ V ◁ biproduct.map a
      iterate 2 rw [← whiskerLeft_comp]
      erw [biproduct.ι_map]))
    (fun {V V'} p => NatTrans.ext (funext fun F => biproduct.hom_ext' _ _ fun k => by
      show biproduct.ι _ k ≫ biproduct.map (fun i => p ▷ F i) ≫
          biproduct.desc (fun i => V' ◁ biproduct.ι F i) =
        biproduct.ι _ k ≫ biproduct.desc (fun i => V ◁ biproduct.ι F i) ≫ p ▷ ⨁ F
      erw [biproduct.ι_map_assoc, biproduct.ι_desc]
      erw [biproduct.ι_desc_assoc]
      exact Eq.symm (whisker_exchange _ _)))

/-- Acting by a fixed `W` is triangulated, since `W ⊗ -` is exact over `ℚ` and the action
is computed on stalks. -/
theorem isTriangulated_actF (K : Type) (M : Q) :
    letI := trivCommShift ((MonoidalLeftAction.curriedAction Q (K → Q)).obj M)
    ((MonoidalLeftAction.curriedAction Q (K → Q)).obj M).IsTriangulated :=
  isTriangulated_of _ fun _ hR k => exTri_whiskerLeft (hR k) M

/-- Forming constant sheaves is triangulated. -/
theorem isTriangulated_constF (K : Type) :
    letI := trivCommShift (constF K)
    (constF K).IsTriangulated :=
  isTriangulated_of_Q _ fun _ hR _ => hR

/-- Summing the stalks over a finite set is triangulated. -/
theorem isTriangulated_sumF (K : Type) [Fintype K] :
    letI := trivCommShift (sumF K)
    (sumF K).IsTriangulated :=
  isTriangulated_to_Q _ fun _ hR => exTri_biproduct_map hR

/-- The external product is triangulated in its second variable. -/
theorem isTriangulated_boxF (K : Type) (E : K → Q) :
    letI := trivCommShift ((boxF K).obj E)
    ((boxF K).obj E).IsTriangulated :=
  isTriangulated_of _ fun _ hR x => exTri_whiskerLeft (hR x.2) (E x.1)

/-- The external product is triangulated in its first variable. -/
theorem isTriangulated_boxFlipF (K : Type) (E : K → Q) :
    letI := trivCommShift ((boxF K).flip.obj E)
    ((boxF K).flip.obj E).IsTriangulated :=
  isTriangulated_of _ fun _ hR x => exTri_whiskerRight (hR x.1) (E x.2)

/-- Pulling back along `φ` is triangulated, since exactness is tested on stalks. -/
theorem isTriangulated_pull {K L : Type} (φ : L → K) :
    letI := trivCommShift (pull φ)
    (pull φ).IsTriangulated :=
  isTriangulated_of _ fun _ hR l => hR (φ l)

/-- Pushing forward along a map `φ` out of a finite set (`φ_! = φ_*`) is triangulated. -/
theorem isTriangulated_push {K L : Type} [Fintype L] (φ : L → K) :
    letI := trivCommShift (push φ)
    (push φ).IsTriangulated :=
  isTriangulated_of _ fun _ hR k => exTri_biproduct_map fun v : {v // φ v = k} => hR v.1

/-- Sheaves of `ℚ`-vector spaces on the finite discrete space `K`, as a Betti sheaf
theory. -/
abbrev disc (K : Type) [Fintype K] [DecidableEq K] : SheafDualityData.{1} Q where
  Shv := K → Q
  ShvSq := K × K → Q
  action := piAction K
  commShift_action := fun _ => trivCommShift ..
  isTriangulated_action V := isTriangulated_actF K V
  constant := constF K
  commShift_constant := trivCommShift ..
  isTriangulated_constant := isTriangulated_constF K
  constantIso := NatIso.ofComponents (fun V => piIso fun _ => (ρ_ V).symm)
    (fun a => funext fun _ => by
      have key := rightUnitor_inv_naturality a
      exact key)
  dualizing := constF K
  commShift_dualizing := trivCommShift ..
  isTriangulated_dualizing := isTriangulated_constF K
  dualizingIso := NatIso.ofComponents (fun V => piIso fun _ => (ρ_ V).symm)
    (fun a => funext fun _ => by
      have key := rightUnitor_inv_naturality a
      exact key)
  projection :=
    Functor.isoWhiskerLeft _ ((Functor.whiskeringRight _ _ _).mapIso (ccIso K)) ≪≫ sumProj K ≪≫
      (Functor.isoWhiskerLeft _ ((Functor.whiskeringLeft _ _ _).mapIso (ccIso K))).symm
  cochains := sumF K
  commShift_cochains := trivCommShift ..
  isTriangulated_cochains := isTriangulated_sumF K
  adjCochains := constSumAdj K
  box := boxF K
  commShift_box _ := trivCommShift _
  isTriangulated_box G := isTriangulated_boxF K G
  commShift_boxFlip := fun _ => trivCommShift ..
  isTriangulated_boxFlip G := isTriangulated_boxFlipF K G
  swap := swapF K
  boxSwap := NatIso.ofComponents (fun G => NatIso.ofComponents
    (fun F => piIso fun x => by dsimp [swapF, Pi.comap]; exact β_ (F x.1) (G x.2))
    (fun a => funext fun _ => by
        dsimp [piAction, piIso]
        simp only [id]
        refine BraidedCategory.braiding_naturality_left _ _))
    (fun b => NatTrans.ext (funext fun _ => funext fun _ => by
        dsimp [piAction, piIso]
        simp only [id]
        refine BraidedCategory.braiding_naturality_right _ _))
  diagPullback := pull (diag K)
  commShift_diagPullback := trivCommShift ..
  isTriangulated_diagPullback := isTriangulated_pull (diag K)
  swapDiagPullback := Iso.refl _
  tensorStarConstant := NatIso.ofComponents (fun V => NatIso.ofComponents
    (fun F => piIso fun s => by dsimp [Pi.comap]; exact β_ (F s) V)
    (fun a => funext fun _ => by
        dsimp [piAction, piIso]
        simp only [id]
        refine BraidedCategory.braiding_naturality_left _ _))
    (fun b => NatTrans.ext (funext fun _ => funext fun _ => by
        dsimp [piAction, piIso]
        simp only [id]
        refine BraidedCategory.braiding_naturality_right _ _))
  diagPushforward := push (diag K)
  commShift_diagPushforward := trivCommShift ..
  isTriangulated_diagPushforward := isTriangulated_push (diag K)
  adjDiag := pullPushAdj (diag K)
  diagPullbackShriek := pull (diag K)
  commShift_diagPullbackShriek := trivCommShift ..
  isTriangulated_diagPullbackShriek := isTriangulated_pull (diag K)
  diagPushforwardProper := push (diag K)
  commShift_diagPushforwardProper := trivCommShift ..
  isTriangulated_diagPushforwardProper := isTriangulated_push (diag K)
  adjDiagShriek := pushPullAdj (diag K)
  constructible F := ∀ k, Module.Finite ℚ (F k)

/-- The inclusion `{p} → S` of a point as a chart. The map `f` is étale, `f_!` extends by
zero and `f^!` takes the stalk at `p`. -/
def pointChart (p : S) : (disc S).Chart where
  S := disc Unit
  lowerShriek := push (fun _ : Unit => p)
  upperShriek := pull (fun _ : Unit => p)
  commShift_upperShriek := trivCommShift ..
  isTriangulated_upperShriek := isTriangulated_pull (fun _ : Unit => p)
  adj := pushPullAdj _
  dualizingIso := Iso.refl _

/-- The points of `K` form an atlas, because a sheaf with zero stalks is zero. -/
def pointAtlas (K : Type) [Fintype K] [DecidableEq K] : (disc K).Atlas where
  ι := ULift K
  chart x := pointChart x.down
  isZero_of_forall_isZero F hF := isZero_pi fun k =>
    @isZero_apply Unit (fun _ => F k) (hF ⟨k⟩) ()

/-- Betti sheaves over `ℚ` on the discrete space `{0, 1}` with two points. Here `Shv` is
`Fun({0, 1}, Vect_ℚ)`, the functor `C·_c` sums the two stalks, `Δ_!` extends by zero away from the
diagonal, and a sheaf is constructible when its stalks are finite-dimensional.
Catalogue: rt-def-compactly-supported-cohomology-functor. -/
def twoPoint : SheafDualityData.{1} Q :=
  disc (Fin 2)

/-- The point `0` as a chart of the two-point space: `f_!` is extension by zero and `f^!` is the
stalk at `0`.
Catalogue: rt-def-compactly-supported-cohomology-functor. -/
def twoPointChart : (disc (Fin 2)).Chart :=
  pointChart 0

/-- The two points `0` and `1` as an atlas of the two-point space.
Catalogue: rt-def-compactly-supported-cohomology-functor. -/
def twoPointAtlas : (disc (Fin 2)).Atlas :=
  pointAtlas (Fin 2)

/-- On `Shv(K)`, the operation `⊗^*` agrees with the tensor product taken pointwise. -/
def curriedTensorIsoTensorStar (K : Type) [Fintype K] [DecidableEq K] :
    curriedTensor (K → Q) ≅ (disc K).tensorStar :=
  NatIso.ofComponents
    (fun A => NatIso.ofComponents (fun B => Iso.refl _) (fun _ => by
      simp only [Iso.refl_hom]
      rfl))
    (fun _ => by
      refine NatTrans.ext (funext fun _ => ?_)
      simp only [Category.comp_id, Category.id_comp, Iso.refl_hom,
        NatIso.ofComponents_hom_app, NatTrans.comp_app]
      rfl)

/-- The functor `W ↦ Hom(W, ℚ)` of linear duals. -/
def dualQ : Qᵒᵖ ⥤ Q :=
  MonoidalClosed.internalHom.flip.obj (𝟙_ Q)

/-- Linear duality applied to each stalk, `(D F)_i = Hom(F_i, ℚ)`. -/
def dualF (K : Type) : (K → Q)ᵒᵖ ⥤ (K → Q) :=
  Functor.pi' fun k => (Pi.eval (fun _ : K => Q) k).op ⋙ dualQ

/-- The bijection between `Hom(G, D E)` and `Hom(C·_c(G ⊗^* E), ℚ)`. -/
def verdierEquiv (E G : S → Q) :
    (G ⟶ (dualF S).obj (op E)) ≃
      ((disc S).compactlySupportedCochains.obj (((disc S).tensorStar.obj G).obj E) ⟶ 𝟙_ Q) :=
  (Equiv.piCongrRight fun s => ((ihom.adjunction (E s)).homEquiv _ _).symm.trans
      ((β_ (E s) (G s)).homCongr (Iso.refl (𝟙_ Q)))).trans
    (Adjunction.ofIsRightAdjoint (disc S).dualizing |>.homEquiv _ _).symm

/-- `verdierEquiv` uncurries stalkwise, braids, and then transposes. -/
theorem verdierEquiv_apply (E G : S → Q) (ψ : G ⟶ (dualF S).obj (op E)) :
    verdierEquiv E G ψ =
      ((Adjunction.ofIsRightAdjoint (disc S).dualizing).homEquiv
        (((disc S).tensorStar.obj G).obj E) (𝟙_ Q)).symm
        (show ((disc S).tensorStar.obj G).obj E ⟶ (disc S).dualizing.obj (𝟙_ Q) from
          fun s => (β_ (E s) (G s)).inv ≫ MonoidalClosed.uncurry (ψ s)) := by
  simp [verdierEquiv]
  rfl

/-- The Verdier duality of a finite discrete space `K`, given by the stalkwise dual
`(D F)_i = Hom(F_i, ℚ)`. -/
def verdierDuality (K : Type) [Fintype K] [DecidableEq K] : (disc K).VerdierDuality where
  dual := dualF K
  iso := NatIso.ofComponents (fun G => NatIso.ofComponents
    (fun F => (verdierEquiv G.unop F.unop).toIso) (fun {F₁ F₂} a => by
      ext φ
      change verdierEquiv _ _ (a.unop ≫ φ) = (disc K).compactlySupportedCochains.map
        (((disc K).tensorStar.map a.unop).app G.unop) ≫ verdierEquiv _ _ φ
      iterate 2 rewrite [verdierEquiv_apply]
      delta SheafDualityData.compactlySupportedCochains
      try dsimp only
      rewrite [← Adjunction.homEquiv_naturality_left_symm]
      congr 1
      funext s
      let θ : F₁.unop s ⟶ (ihom (G.unop s)).obj (𝟙_ Q) := φ s
      change (β_ (G.unop s) (F₂.unop s)).inv ≫ MonoidalClosed.uncurry (a.unop s ≫ θ) =
        a.unop s ▷ G.unop s ≫ (β_ (G.unop s) (F₁.unop s)).inv ≫ MonoidalClosed.uncurry θ
      rw [MonoidalClosed.uncurry_natural_left]
      exact (BraidedCategory.braiding_inv_naturality_left_assoc _ _ _).symm))
    (fun {G₁ G₂} b => by
      ext F φ
      change verdierEquiv _ _ (φ ≫ (dualF K).map b) = (disc K).compactlySupportedCochains.map
        (((disc K).tensorStar.obj F.unop).map b.unop) ≫ verdierEquiv _ _ φ
      iterate 2 rewrite [verdierEquiv_apply]
      delta SheafDualityData.compactlySupportedCochains
      try dsimp only
      rewrite [← Adjunction.homEquiv_naturality_left_symm]
      congr 1
      funext s
      change _ = (F.unop s ◁ b.unop s) ≫ _
      let θ : F.unop s ⟶ (ihom (G₁.unop s)).obj (𝟙_ Q) := φ s
      change (β_ (G₂.unop s) (F.unop s)).inv ≫ MonoidalClosed.uncurry
        (θ ≫ (MonoidalClosed.pre (b.unop s)).app (𝟙_ Q)) =
        F.unop s ◁ b.unop s ≫ (β_ (G₁.unop s) (F.unop s)).inv ≫ MonoidalClosed.uncurry θ
      rewrite [MonoidalClosed.uncurry_pre_app]
      refine (BraidedCategory.braiding_inv_naturality_right_assoc _ _ _).symm)

/-- If every summand except the `i`-th is zero, the finite biproduct is isomorphic to
`V i`. -/
@[simps]
def biprodConc {J : Type} [Fintype J] [DecidableEq J] (V : J → Q) (i : J)
    (hV : ∀ k, k ≠ i → IsZero (V k)) : ⨁ V ≅ V i where
  hom := biproduct.π V i
  inv := biproduct.ι V i
  hom_inv_id := by
    refine biproduct.hom_ext' _ _ fun k => ?_
    by_cases hk : k = i
    · subst hk
      simp
    · exact (hV k hk).eq_of_src _ _

/-- The biproduct of an empty family is zero. -/
theorem isZero_biprod_empty {K : Type} [Fintype K] [IsEmpty K] (V : K → Q) : IsZero (⨁ V) :=
  (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext' _ _ fun k => (IsEmpty.false k).elim)

/-- The pairing sending `(F₁, F₂)` to `⨁_i F₁ i ⊗ F₂ i`, written out explicitly. -/
abbrev sumPairing (K : Type) [Fintype K] [DecidableEq K] : (K → Q) ⥤ (K → Q) ⥤ Q :=
  (disc K).tensorStar ⋙ (Functor.whiskeringRight _ _ _).obj (sumF K)

/-- Contracting a kernel `K` with `F` in the second variable (`id ⊗ ev`); the value at `i`
is `⨁_j K(i, j) ⊗ F j`. -/
@[simps]
def contractF (J : Type) [Fintype J] : (J × J → Q) ⥤ (J → Q) ⥤ (J → Q) where
  obj K :=
    { obj F s := ⨁ fun t => K (s, t) ⊗ F t
      map a s := biproduct.map fun t => K (s, t) ◁ a t
      map_id _ := by
        refine funext fun _ => biproduct.hom_ext _ _ fun _ => ?_
        simp
      map_comp _ _ := by
        refine funext fun _ => biproduct.hom_ext _ _ fun _ => ?_
        simp }
  map κ :=
    { app F s := biproduct.map fun t => κ (s, t) ▷ F t
      naturality _ _ _ := funext fun _ => biproduct.hom_ext _ _ fun _ => by
        simp [whisker_exchange] }
  map_id _ := by
    refine NatTrans.ext (funext fun _ => funext fun _ => biproduct.hom_ext _ _ fun _ => ?_)
    simp
  map_comp _ _ := by
    refine NatTrans.ext (funext fun _ => funext fun _ => biproduct.hom_ext _ _ fun _ => ?_)
    simp

/-- Contracting a kernel `K` with `F` in the first variable (`ev ⊗ id`); the value at `j`
is `⨁_i F i ⊗ K(i, j)`. -/
@[simps]
def contractDualF (J : Type) [Fintype J] : (J × J → Q) ⥤ (J → Q) ⥤ (J → Q) where
  obj K :=
    { obj F t := ⨁ fun s => F s ⊗ K (s, t)
      map a t := biproduct.map fun s => a s ▷ K (s, t)
      map_id _ := by
        refine funext fun _ => biproduct.hom_ext _ _ fun _ => ?_
        simp
      map_comp _ _ := by
        refine funext fun _ => biproduct.hom_ext _ _ fun _ => ?_
        simp }
  map κ :=
    { app F t := biproduct.map fun s => F s ◁ κ (s, t)
      naturality _ _ _ := funext fun _ => biproduct.hom_ext _ _ fun _ => by
        simp [whisker_exchange] }
  map_id _ := by
    refine NatTrans.ext (funext fun _ => funext fun _ => biproduct.hom_ext _ _ fun _ => ?_)
    simp
  map_comp _ _ := by
    refine NatTrans.ext (funext fun _ => funext fun _ => biproduct.hom_ext _ _ fun _ => ?_)
    simp

/-- Moving the constant factor `M` out of the sum and to the right,
`⨁_s (M ⊗ F s) ⊗ G s ≅ (⨁_s F s ⊗ G s) ⊗ M`. -/
def cbIso (M : Q) (F G : S → Q) :
    (⨁ fun s => (M ⊗ F s) ⊗ G s) ≅ (⨁ fun s => F s ⊗ G s) ⊗ M :=
  biproduct.mapIso (fun s => α_ M (F s) (G s) ≪≫ β_ M (F s ⊗ G s)) ≪≫
    ((tensorRight M).mapBiproduct (fun s => F s ⊗ G s)).symm

omit [DecidableEq S] in
/-- The restriction of `cbIso` to the `s`-th summand. -/
@[reassoc]
theorem ι_cbIso_hom (M : Q) (F G : S → Q) (s : S) :
    biproduct.ι _ s ≫ (cbIso M F G).hom =
      (α_ M (F s) (G s)).hom ≫ (β_ M (F s ⊗ G s)).hom ≫
        biproduct.ι (fun t => F t ⊗ G t) s ▷ M := by
  simp only [Category.assoc, cbIso, biproduct.ι_map_assoc, biproduct.ι_desc,
    biproduct.mapIso_hom, Functor.mapBiproduct_inv, Iso.symm_hom, Iso.trans_hom]
  rfl

/-- Moving the constant right-hand factor `M` out of the sum,
`⨁_s F s ⊗ (G s ⊗ M) ≅ (⨁_s F s ⊗ G s) ⊗ M`. -/
def cdIso (F G : S → Q) (M : Q) :
    (⨁ fun s => F s ⊗ (G s ⊗ M)) ≅ (⨁ fun s => F s ⊗ G s) ⊗ M :=
  biproduct.mapIso (fun s => (α_ (F s) (G s) M).symm) ≪≫
    ((tensorRight M).mapBiproduct (fun s => F s ⊗ G s)).symm

omit [DecidableEq S] in
/-- The restriction of `cdIso` to the `s`-th summand. -/
@[reassoc]
theorem ι_cdIso_hom (F G : S → Q) (M : Q) (s : S) :
    biproduct.ι _ s ≫ (cdIso F G M).hom =
      (α_ (F s) (G s) M).inv ≫ biproduct.ι (fun t => F t ⊗ G t) s ▷ M := by
  simp only [cdIso, biproduct.ι_map_assoc, biproduct.ι_desc, biproduct.mapIso_hom,
    Functor.mapBiproduct_inv, Iso.symm_hom, Iso.trans_hom]
  rfl

/-- The isomorphism `(M ⊗ N) ⊗ V ≅ (N ⊗ V) ⊗ M` is natural in the variable `V`. -/
@[reassoc]
theorem abNatX (M N : Q) {V W : Q} (p : V ⟶ W) :
    (M ⊗ N) ◁ p ≫ (α_ M N W).hom ≫ (β_ M (N ⊗ W)).hom =
      (α_ M N V).hom ≫ (β_ M (N ⊗ V)).hom ≫ (N ◁ p) ▷ M := by
  have slide := BraidedCategory.braiding_naturality_right M (N ◁ p)
  rw [associator_naturality_right_assoc, slide]

/-- The isomorphism `(M ⊗ N) ⊗ V ≅ (N ⊗ V) ⊗ M` is natural in the variable `M`. -/
@[reassoc]
theorem abNatA (N V : Q) {M M' : Q} (p : M ⟶ M') :
    (p ▷ N) ▷ V ≫ (α_ M' N V).hom ≫ (β_ M' (N ⊗ V)).hom =
      (α_ M N V).hom ≫ (β_ M (N ⊗ V)).hom ≫ (N ⊗ V) ◁ p := by
  have slide := BraidedCategory.braiding_naturality_left p (N ⊗ V)
  rw [associator_naturality_left_assoc, slide]

/-- The isomorphism `(M ⊗ N) ⊗ V ≅ (N ⊗ V) ⊗ M` is natural in the variable `N`. -/
@[reassoc]
theorem abNatB (M V : Q) {N N' : Q} (p : N ⟶ N') :
    (M ◁ p) ▷ V ≫ (α_ M N' V).hom ≫ (β_ M (N' ⊗ V)).hom =
      (α_ M N V).hom ≫ (β_ M (N ⊗ V)).hom ≫ (p ▷ V) ▷ M := by
  have slide := BraidedCategory.braiding_naturality_right M (p ▷ V)
  rw [associator_naturality_middle_assoc, slide]

/-- Contracting a box against its second factor, `(id ⊗ ev)(F₁ ⊠ F₂, F) ≅ ev(F₂, F) · F₁`. -/
def contractBox (K : Type) [Fintype K] [DecidableEq K] :
    (disc K).box ⋙ (Functor.whiskeringRight _ _ _).obj (contractF K) ≅
      (disc K).act.flip ⋙ Functor.whiskeringRight _ _ _ ⋙
        (Functor.whiskeringLeft _ _ _).obj (sumPairing K) :=
  NatIso.ofComponents (fun A => NatIso.ofComponents (fun B => NatIso.ofComponents
    (fun F => piIso fun s => cbIso (A s) B F)
    (fun {X Y} f => by
      refine funext fun s => biproduct.hom_ext' _ _ fun t => ?_
      show biproduct.ι _ t ≫ biproduct.map (fun t => (A s ⊗ B t) ◁ f t) ≫
          (cbIso (A s) B Y).hom =
        biproduct.ι _ t ≫ (cbIso (A s) B X).hom ≫ biproduct.map (fun t => B t ◁ f t) ▷ A s
      rw [biproduct.ι_map_assoc, ι_cbIso_hom, abNatX_assoc,
        ι_cbIso_hom_assoc, ← comp_whiskerRight,
        ← comp_whiskerRight, biproduct.ι_map]))
    (fun {X Y} f => by
      refine NatTrans.ext (funext fun F => funext fun s => biproduct.hom_ext' _ _ fun t => ?_)
      show biproduct.ι _ t ≫ biproduct.map (fun t => (A s ◁ f t) ▷ F t) ≫
          (cbIso (A s) Y F).hom =
        biproduct.ι _ t ≫ (cbIso (A s) X F).hom ≫ biproduct.map (fun t => f t ▷ F t) ▷ A s
      rw [biproduct.ι_map_assoc, ι_cbIso_hom, abNatB_assoc,
        ι_cbIso_hom_assoc, ← comp_whiskerRight,
        ← comp_whiskerRight, biproduct.ι_map]))
    (fun {X Y} f => by
      refine NatTrans.ext (funext fun B => NatTrans.ext (funext fun F => funext fun s =>
        biproduct.hom_ext' _ _ fun t => ?_))
      show biproduct.ι _ t ≫ biproduct.map (fun t => (f s ▷ B t) ▷ F t) ≫
          (cbIso (Y s) B F).hom =
        biproduct.ι _ t ≫ (cbIso (X s) B F).hom ≫ (⨁ fun t => B t ⊗ F t) ◁ f s
      rw [biproduct.ι_map_assoc, ι_cbIso_hom, abNatA_assoc, ι_cbIso_hom_assoc,
        whisker_exchange])

/-- Contracting a box against its first factor, `(ev ⊗ id)(F₁ ⊠ F₂, F) ≅ ev(F, F₁) · F₂`. -/
def contractDualBox (K : Type) [Fintype K] [DecidableEq K] :
    (disc K).box ⋙ (Functor.whiskeringRight _ _ _).obj (contractDualF K) ≅
      (sumPairing K).flip ⋙ Functor.whiskeringLeft _ _ _ ⋙
        (Functor.whiskeringLeft _ _ _).obj (disc K).act.flip :=
  NatIso.ofComponents (fun A => NatIso.ofComponents (fun B => NatIso.ofComponents
    (fun F => piIso fun t => cdIso F A (B t))
    (fun {X Y} f => by
      refine funext fun t => biproduct.hom_ext' _ _ fun s => ?_
      show biproduct.ι _ s ≫ biproduct.map (fun s => f s ▷ (A s ⊗ B t)) ≫
          (cdIso Y A (B t)).hom =
        biproduct.ι _ s ≫ (cdIso X A (B t)).hom ≫ biproduct.map (fun s => f s ▷ A s) ▷ B t
      rw [biproduct.ι_map_assoc, ι_cdIso_hom, associator_inv_naturality_left_assoc,
        ι_cdIso_hom_assoc, ← comp_whiskerRight, ← comp_whiskerRight, biproduct.ι_map]))
    (fun {X Y} f => by
      refine NatTrans.ext (funext fun F => funext fun t => biproduct.hom_ext' _ _ fun s => ?_)
      show biproduct.ι _ s ≫ biproduct.map (fun s => F s ◁ A s ◁ f t) ≫
          (cdIso F A (Y t)).hom =
        biproduct.ι _ s ≫ (cdIso F A (X t)).hom ≫ (⨁ fun s => F s ⊗ A s) ◁ f t
      rw [biproduct.ι_map_assoc, ι_cdIso_hom, associator_inv_naturality_right_assoc,
        ι_cdIso_hom_assoc, whisker_exchange]))
    (fun {X Y} f => by
      refine NatTrans.ext (funext fun B => NatTrans.ext (funext fun F => funext fun t =>
        biproduct.hom_ext' _ _ fun s => ?_))
      show biproduct.ι _ s ≫ biproduct.map (fun s => F s ◁ f s ▷ B t) ≫
          (cdIso F Y (B t)).hom =
        biproduct.ι _ s ≫ (cdIso F X (B t)).hom ≫ biproduct.map (fun s => F s ◁ f s) ▷ B t
      rw [biproduct.ι_map_assoc, ι_cdIso_hom, associator_inv_naturality_middle_assoc,
        ι_cdIso_hom_assoc, ← comp_whiskerRight, ← comp_whiskerRight, biproduct.ι_map])

/-- No point of `K` is sent by the diagonal to `(k, l)` when `k ≠ l`. -/
theorem isEmpty_diag_fibre {K : Type} {k l : K} (hkl : k ≠ l) :
    IsEmpty {x : K // diag K x = (k, l)} := by
  refine ⟨?_⟩
  rintro ⟨x, hx⟩
  obtain ⟨hk, hl⟩ := Prod.mk.inj hx
  exact hkl (hk.symm.trans hl)

/-- On the diagonal, `Δ_!(ℚ)` has stalk `ℚ`. -/
def diagStalk (s : S) : (disc S).diagonalUnit (s, s) ≅ 𝟙_ Q :=
  biprodConc (fun _ : {x : S // diag S x = (s, s)} => 𝟙_ Q) ⟨s, rfl⟩ fun x hx =>
    False.elim (hx (Subtype.ext (Prod.mk.inj x.2).1))

/-- Off the diagonal, `Δ_!(ℚ)` has zero stalk. -/
theorem isZero_diagonalUnit {s t : S} (hst : s ≠ t) :
    IsZero ((disc S).diagonalUnit (s, t)) := by
  have := isEmpty_diag_fibre hst
  exact isZero_biprod_empty _

/-- The first zigzag identity, `(id ⊗ ev)(Δ_!ℚ, F) ≅ F`. -/
def zigzagIso (K : Type) [Fintype K] [DecidableEq K] :
    (contractF K).obj (disc K).diagonalUnit ≅ 𝟭 (K → Q) :=
  NatIso.ofComponents (fun F => piIso fun s =>
    biprodConc (fun t => (disc K).diagonalUnit (s, t) ⊗ F t) s (fun _ ht =>
      SingularSupportBettiDualitySanity.isZero_tensor_left _ (isZero_diagonalUnit ht.symm)) ≪≫
      whiskerRightIso (diagStalk s) (F s) ≪≫ λ_ (F s))
    (fun {X Y} f => by
      refine funext fun s => ?_
      show biproduct.map (fun t => (disc K).diagonalUnit (s, t) ◁ f t) ≫
          biproduct.π _ s ≫ (diagStalk s).hom ▷ Y s ≫ (λ_ (Y s)).hom =
        (biproduct.π _ s ≫ (diagStalk s).hom ▷ X s ≫ (λ_ (X s)).hom) ≫ f s
      rewrite [biproduct.map_π_assoc]
      rewrite [whisker_exchange_assoc, leftUnitor_naturality]
      simp)

/-- The second zigzag identity, `(ev ⊗ id)(Δ_!ℚ, F) ≅ F`. -/
def zigzagDualIso (K : Type) [Fintype K] [DecidableEq K] :
    (contractDualF K).obj (disc K).diagonalUnit ≅ 𝟭 (K → Q) :=
  NatIso.ofComponents (fun F => piIso fun t =>
    biprodConc (fun s => F s ⊗ (disc K).diagonalUnit (s, t)) t (fun s hs =>
      SingularSupportBettiDualitySanity.isZero_tensor_right _ (isZero_diagonalUnit hs)) ≪≫
      whiskerLeftIso (F t) (diagStalk t) ≪≫ ρ_ (F t))
    (fun {X Y} f => by
      refine funext fun t => ?_
      show biproduct.map (fun s => f s ▷ (disc K).diagonalUnit (s, t)) ≫
          biproduct.π _ t ≫ Y t ◁ (diagStalk t).hom ≫ (ρ_ (Y t)).hom =
        (biproduct.π _ t ≫ X t ◁ (diagStalk t).hom ≫ (ρ_ (X t)).hom) ≫ f t
      rewrite [biproduct.map_π_assoc]
      rewrite [← whisker_exchange_assoc, rightUnitor_naturality]
      simp)

/-- Taking the stalk at a point of a discrete space commutes with coproducts. -/
theorem preservesColimitsOfShape_eval {I : Type} (T : Type) (x : I) :
    PreservesColimitsOfShape (Discrete T) (Pi.eval (fun _ : I => Q) x) := by
  refine ⟨fun {K} => ?_⟩
  exact preservesColimit_of_preserves_colimit_cocone
    (pi.coconeOfCoconeEvalIsColimit (fun k => colimit.isColimit (K ⋙ Pi.eval _ k)))
    (colimit.isColimit (K ⋙ Pi.eval _ x))

/-- Coproducts are preserved by a functor into sheaves on a discrete space as soon as
they are preserved by each of its stalks. -/
theorem preservesColimitsOfShape_of_eval {C : Type*} [Category C] {I : Type} (T : Type)
    (G : C ⥤ (I → Q))
    (hG : ∀ x, PreservesColimitsOfShape (Discrete T) (G ⋙ Pi.eval _ x)) :
    PreservesColimitsOfShape (Discrete T) G := by
  refine ⟨fun {K} => ⟨fun {t} ht => ⟨?_⟩⟩⟩
  exact (pi.coconeOfCoconeEvalIsColimit (F := K ⋙ G)
    (c := fun k => (G ⋙ Pi.eval _ k).mapCocone t)
    (fun k => isColimitOfPreserves (G ⋙ Pi.eval _ k) ht) :)

/-- Tensoring vector spaces on the right with `X` commutes with colimits. -/
theorem preservesColimits_tensorRight (X : Q) : PreservesColimits (tensorRight X) := by
  have : PreservesColimits (tensorLeft X) := (ihom.adjunction X).leftAdjoint_preservesColimits
  exact preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)

/-- The direct sum functor `⨁`, being a left adjoint, commutes with colimits. -/
theorem preservesColimits_sumF (K : Type) [Fintype K] : PreservesColimits (sumF K) := by
  exact (sumConstAdj K).leftAdjoint_preservesColimits

/-- `id ⊗ ev` commutes with coproducts in the variable from `Shv(S × S)`. -/
theorem continuous_contractF (K : Type) [Fintype K] (F : K → Q) (T : Type) :
    PreservesColimitsOfShape (Discrete T) ((contractF K).flip.obj F) := by
  refine preservesColimitsOfShape_of_eval T _ fun s => ?_
  have hsum := preservesColimits_sumF K
  have hrow : PreservesColimitsOfShape (Discrete T)
      (Functor.pi' fun t => Pi.eval (fun _ : K × K => Q) (s, t) ⋙ tensorRight (F t)) := by
    refine preservesColimitsOfShape_of_eval T _ fun t => ?_
    have hev := preservesColimitsOfShape_eval (I := K × K) T (s, t)
    have hten := preservesColimits_tensorRight (F t)
    have key : PreservesColimitsOfShape (Discrete T)
        (Pi.eval (fun _ : K × K => Q) (s, t) ⋙ tensorRight (F t)) := inferInstance
    exact key
  have key : PreservesColimitsOfShape (Discrete T)
      ((Functor.pi' fun t => Pi.eval (fun _ : K × K => Q) (s, t) ⋙ tensorRight (F t)) ⋙
        sumF K) := inferInstance
  exact key

/-- `ev ⊗ id` commutes with coproducts in the variable from `Shv(S × S)`. -/
theorem continuous_contractDualF (K : Type) [Fintype K] (F : K → Q) (T : Type) :
    PreservesColimitsOfShape (Discrete T) ((contractDualF K).flip.obj F) := by
  refine preservesColimitsOfShape_of_eval T _ fun t => ?_
  have hsum := preservesColimits_sumF K
  have hcol : PreservesColimitsOfShape (Discrete T)
      (Functor.pi' fun s => Pi.eval (fun _ : K × K => Q) (s, t) ⋙ tensorLeft (F s)) := by
    refine preservesColimitsOfShape_of_eval T _ fun s => ?_
    have hev := preservesColimitsOfShape_eval (I := K × K) T (s, t)
    have hten : PreservesColimits (tensorLeft (F s)) :=
      (ihom.adjunction (F s)).leftAdjoint_preservesColimits
    have key : PreservesColimitsOfShape (Discrete T)
        (Pi.eval (fun _ : K × K => Q) (s, t) ⋙ tensorLeft (F s)) := inferInstance
    exact key
  have key : PreservesColimitsOfShape (Discrete T)
      ((Functor.pi' fun s => Pi.eval (fun _ : K × K => Q) (s, t) ⋙ tensorLeft (F s)) ⋙
        sumF K) := inferInstance
  exact key

/-- The skyscraper sheaf at `s` with value `W`, written `(δ_s W)_i = ⨁_{s = i} W`. -/
abbrev sky (s : S) (W : Q) : S → Q := fun t => ⨁ fun _ : {_u : Unit // s = t} => W

/-- At its own point a skyscraper has stalk `W`. -/
def skyStalk {K : Type} [DecidableEq K] (k : K) (W : Q) :
    (⨁ fun _ : {_u : Unit // k = k} => W) ≅ W :=
  biprodConc _ ⟨(), rfl⟩ fun _ hne => False.elim (hne (Subtype.ext rfl))

/-- At any other point a skyscraper has zero stalk. -/
theorem isZero_sky {K : Type} [DecidableEq K] {k l : K} (hkl : k ≠ l) (W : Q) :
    IsZero (⨁ fun _ : {_u : Unit // k = l} => W) := by
  have : IsEmpty {_u : Unit // k = l} := ⟨fun v => hkl v.2⟩
  exact isZero_biprod_empty _

/-- The box `δ_{a.1}(G a) ⊠ δ_{a.2}(ℚ)` is the skyscraper at `a` with stalk `G a`. -/
def boxSkyIso (G : S × S → Q) (a : S × S) :
    ((disc S).box.obj (sky a.1 (G a))).obj (sky a.2 (𝟙_ Q)) ≅
      fun b => ⨁ fun _ : {_u : Unit // a = b} => G b :=
  piIso fun b =>
    if h : a = b then by
      subst h
      exact tensorIso (skyStalk a.1 (G a)) (skyStalk a.2 (𝟙_ Q)) ≪≫
        ρ_ (G a) ≪≫ (skyStalk a (G a)).symm
    else
      IsZero.iso (by
        rcases eq_or_ne a.1 b.1 with hfst | hfst
        · exact SingularSupportBettiDualitySanity.isZero_tensor_right _ (isZero_sky
            (fun hsnd => h (Prod.ext hfst hsnd)) _)
        · exact SingularSupportBettiDualitySanity.isZero_tensor_left _ (isZero_sky hfst _))
        (isZero_sky h _)

/-- Boxes generate `Shv(S × S)`, since any `G` is the coproduct over `p` of its
skyscrapers `δ_p(G p) = δ_{p.1}(G p) ⊠ δ_{p.2}(ℚ)`. -/
theorem isGeneratedByBoxes (K : Type) [Fintype K] [DecidableEq K] :
    (disc K).IsGeneratedByBoxes := by
  intro P hbox _ _ hcoprod G
  let D : K × K → (K × K → Q) := fun a b => ⨁ fun _ : {_u : Unit // a = b} => G b
  have hD (a : K × K) : P (D a) := P.prop_of_iso (boxSkyIso G a) (hbox _ _)
  refine (hcoprod (K × K)).colimitsOfShape_le G ⟨{
    diag := Discrete.functor D
    ι := Discrete.natTrans fun a b => biproduct.desc fun _ => 𝟙 (G b)
    isColimit :=
      { desc := fun c b => biproduct.ι (fun _ : {_u : Unit // b = b} => G b) ⟨(), rfl⟩ ≫
          c.ι.app ⟨b⟩ b
        fac := fun c a => funext fun b => biproduct.hom_ext' _ _ fun v => by
          obtain ⟨a⟩ := a
          obtain ⟨⟨⟩, hab⟩ := v
          subst hab
          show biproduct.ι _ _ ≫ biproduct.desc (fun _ => 𝟙 (G a)) ≫
            biproduct.ι (fun _ : {_u : Unit // a = a} => G a) ⟨(), rfl⟩ ≫ c.ι.app ⟨a⟩ a =
            biproduct.ι _ _ ≫ c.ι.app ⟨a⟩ a
          rewrite [biproduct.ι_desc_assoc]
          exact Category.id_comp _
        uniq := fun c f hf => funext fun b => by
          show f b = biproduct.ι (fun _ : {_u : Unit // b = b} => G b) ⟨(), rfl⟩ ≫ c.ι.app ⟨b⟩ b
          rw [← hf ⟨b⟩]
          show f b = biproduct.ι _ _ ≫ biproduct.desc (fun _ => 𝟙 (G b)) ≫ f b
          rewrite [biproduct.ι_desc_assoc]
          exact (Category.id_comp _).symm }
    prop_diag_obj := fun a => hD a.as }⟩

/-- Exactness of `⊗` and `⨁` makes `id ⊗ ev` triangulated in `Shv(S × S)`. -/
theorem isTriangulated_contractF (K : Type) [Fintype K] (F : K → Q) :
    letI := trivCommShift ((contractF K).flip.obj F)
    ((contractF K).flip.obj F).IsTriangulated :=
  isTriangulated_of _ fun _ hdist s =>
    exTri_biproduct_map fun t => exTri_whiskerRight (hdist (s, t)) (F t)

/-- Exactness of `⊗` and `⨁` makes `ev ⊗ id` triangulated in `Shv(S × S)`. -/
theorem isTriangulated_contractDualF (K : Type) [Fintype K] (F : K → Q) :
    letI := trivCommShift ((contractDualF K).flip.obj F)
    ((contractDualF K).flip.obj F).IsTriangulated :=
  isTriangulated_of _ fun _ hdist t =>
    exTri_biproduct_map fun s => exTri_whiskerLeft (hdist (s, t)) (F s)

/-- `Shv(K)` is self-dual, with `Δ_!(ℚ)` as unit and `⨁_i F₁ i ⊗ F₂ i` as counit. -/
def sumSelfDuality (K : Type) [Fintype K] [DecidableEq K] :
    (disc K).SelfDuality (sumPairing K) where
  isTensorProduct := isGeneratedByBoxes K
  unit := (disc K).diagonalUnit
  contract := contractF K
  contract_box := contractBox K
  continuous_contract G T := continuous_contractF K G T
  commShift_contract _ := trivCommShift _
  isTriangulated_contract G := isTriangulated_contractF K G
  zigzag := zigzagIso K
  contractDual := contractDualF K
  contractDual_box := contractDualBox K
  continuous_contractDual G T := continuous_contractDualF K G T
  commShift_contractDual _ := trivCommShift _
  isTriangulated_contractDual G := isTriangulated_contractDualF K G
  zigzagDual := zigzagDualIso K

/-- The compactly supported pairing is the explicit one,
`C·_c(K, F₁ ⊗^* F₂) ≅ ⨁_i F₁ i ⊗ F₂ i`. -/
def compactPairingIso (K : Type) [Fintype K] [DecidableEq K] :
    (disc K).compactPairing ≅ sumPairing K :=
  Functor.isoWhiskerLeft _ ((Functor.whiskeringRight _ _ _).mapIso (ccIso K))

/-- For `S` finite and discrete, `Shv(S)` is Verdier self-dual. -/
def diagSelfDuality (K : Type) [Fintype K] [DecidableEq K] :
    (disc K).DiagonalSelfDuality where
  toSelfDuality :=
    SingularSupportBettiDualitySanity.selfDualityOfIso
      (sumSelfDuality K) (compactPairingIso K).symm
  unitIso := Iso.refl _

/-- `Shv^all` of the two-point space `{0, 1}`, a finite CW complex of dimension `0`, is self-dual
under the pairing `(F₁, F₂) ↦ C·_c({0, 1}, F₁ ⊗^* F₂) = F₁ 0 ⊗ F₂ 0 ⊕ F₁ 1 ⊗ F₂ 1`. The unit is
`Δ_!(ℚ)`, and the two contractions are `(K, F) ↦ (i ↦ ⨁_j K(i, j) ⊗ F j)` and
`(K, F) ↦ (j ↦ ⨁_i F i ⊗ K(i, j))`.
Catalogue: rt-con-self-duality-shv-all-via-compactly-supported-pairing. -/
def twoPointSelfDuality :
    (disc (Fin 2)).SelfDuality (disc (Fin 2)).compactPairing :=
  diagSelfDuality (Fin 2) |>.toSelfDuality

/-- `Shv^all` of the two-point space `{0, 1}` with its Verdier self-duality. The unit `Δ_!π^*ℚ` is
`ℚ` on the diagonal, extended by zero; the counit is `π_!Δ^*(F₁ ⊠ F₂) = C·_c(F₁ ⊗^* F₂)`.
Catalogue: rt-con-verdier-self-duality-shv-all-stack. -/
def twoPointDiagSelfDual :
    (disc (Fin 2)).DiagonalSelfDuality :=
  diagSelfDuality (Fin 2)

/-- The Verdier duality functor of the two-point space `{0, 1}` is the stalkwise linear dual
`(D F)_i = Hom_ℚ(F_i, ℚ)`; it satisfies
`Hom(F, D F') ≃ Hom(C·_c(F ⊗^* F'), ℚ) = Hom(F 0 ⊗ F' 0 ⊕ F 1 ⊗ F' 1, ℚ)`.
Catalogue: rt-def-verdier-duality-functor. -/
def twoPointVerdierDuality :
    (disc (Fin 2)).VerdierDuality :=
  verdierDuality (Fin 2)

section Compact

variable {K J : Type} (W : J → K → Q) [HasCoproduct W]

/-- The map `∐ W → W b` that is the identity on the `b`-th summand and kills the rest. -/
def projC [DecidableEq J] (b : J) :
    ∐ W ⟶ W b :=
  Sigma.desc fun a => if e : a = b then eqToHom (congrArg W e) else 0

/-- The restriction of `projC` to each summand. -/
theorem ι_projC [DecidableEq J] (a b : J) :
    Sigma.ι W a ≫ projC W b =
      if e : a = b then eqToHom (congrArg W e) else 0 := by
  unfold projC
  rw [Sigma.ι_desc]

/-- Projecting `∑ xₐ ≫ ιₐ` to the `b`-th summand recovers `x b`. -/
theorem toAddMonoid_comp_projC [DecidableEq J] (V : K → Q)
    (x : DirectSum J fun a => V ⟶ W a) (b : J) :
    (DirectSum.toAddMonoid fun a => Preadditive.rightComp V (Sigma.ι W a)) x ≫
      projC W b = x b := by
  induction x using DirectSum.induction_on with
  | of a φ =>
    rw [DirectSum.toAddMonoid_of]
    change (φ ≫ Sigma.ι W a) ≫ projC W b = _
    rw [Category.assoc, ι_projC]
    by_cases hab : a = b
    · subst hab
      rewrite [dif_pos rfl, eqToHom_refl, Category.comp_id]
      rw [DirectSum.of_eq_same]
    · rw [dif_neg hab, Limits.comp_zero]
      exact (DirectSum.of_eq_of_ne (β := fun i => V ⟶ W i) a b φ (Ne.symm hab)).symm
  | add y z hy hz =>
    rw [map_add, Preadditive.add_comp, hy, hz, DirectSum.add_apply]
  | zero =>
    rewrite [map_zero, Limits.zero_comp, DirectSum.zero_apply]
    rfl

/-- The endomorphism `∑_{a ∈ A} projₐ ≫ ιₐ` of `∐ W`, projecting onto the summands
in `A`. -/
def epsC [DecidableEq J] (A : Finset J) : ∐ W ⟶ ∐ W :=
  ∑ a ∈ A, projC W a ≫ Sigma.ι W a

/-- A summand indexed by an element of `A` is left alone by `epsC A`. -/
theorem ι_epsC [DecidableEq J] {A : Finset J} {b : J} (hb : b ∈ A) :
    Sigma.ι W b ≫ epsC W A = Sigma.ι W b := by
  have same : Sigma.ι W b ≫ projC W b = 𝟙 (W b) := by
    rw [ι_projC, dif_pos rfl, eqToHom_refl]
  have other (a : J) (hab : a ≠ b) : Sigma.ι W b ≫ projC W a = 0 := by
    rw [ι_projC, dif_neg (Ne.symm hab)]
  unfold epsC
  rw [Preadditive.comp_sum, Finset.sum_eq_single_of_mem b hb]
  · rw [← Category.assoc, same, Category.id_comp]
  · intro a _ hab
    rw [← Category.assoc, other a hab, Limits.zero_comp]

/-- The subspace of the stalk at `k` generated by the images of all the summands. -/
def spanC (k : K) : Submodule ℚ ((∐ W) k) :=
  ⨆ a, LinearMap.range ((Sigma.ι W a) k).hom

/-- The summands generate every stalk of a coproduct. Indeed the projection to the
quotient by `spanC` restricts to zero on each summand, hence vanishes. -/
theorem spanC_eq_top (k : K) :
    spanC W k = ⊤ := by
  have inSpan (l : K) (v : (∐ W) l) : (spanC W l).mkQ v = 0 ↔ v ∈ spanC W l := by
    simp only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  let toQuot : ∐ W ⟶ (fun l => ModuleCat.of ℚ ((∐ W) l ⧸ spanC W l)) :=
    fun l => ModuleCat.ofHom (spanC W l).mkQ
  have vanish : toQuot = 0 := by
    refine Sigma.hom_ext _ _ fun a => ?_
    rw [Limits.comp_zero]
    funext l
    refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    change (spanC W l).mkQ (((Sigma.ι W a) l).hom v) = 0
    refine (inSpan l _).2 ?_
    exact Submodule.mem_iSup_of_mem a (LinearMap.mem_range_self _ v)
  refine Submodule.eq_top_iff'.2 fun y => ?_
  have dead := congrArg (fun φ => (φ k).hom y) vanish
  change (spanC W k).mkQ y = 0 at dead
  exact (inSpan k y).1 dead

/-- Given an element of a stalk of a coproduct, `epsC A` fixes it as soon as `A` is large
enough. -/
theorem exists_finset_epsC [DecidableEq J] (k : K) (v : (∐ W) k) :
    ∃ A₀ : Finset J, ∀ A, A₀ ⊆ A → ((epsC W A) k).hom v = v := by
  have hv : v ∈ spanC W k := by
    rw [spanC_eq_top]
    exact Submodule.mem_top
  obtain ⟨A₀, hA₀⟩ := Submodule.mem_iSup_iff_exists_finset.1 hv
  refine ⟨A₀, fun A hsub => ?_⟩
  have fixed (u : (∐ W) k) :
      u ∈ LinearMap.ker (((epsC W A) k).hom - LinearMap.id) ↔ ((epsC W A) k).hom u = u := by
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  have hker : (⨆ a ∈ A₀, LinearMap.range ((Sigma.ι W a) k).hom) ≤
      LinearMap.ker (((epsC W A) k).hom - LinearMap.id) := by
    refine iSup₂_le fun a ha => ?_
    rintro _ ⟨u, rfl⟩
    refine (fixed _).2 ?_
    exact congrArg (fun φ => (φ k).hom u) (ι_epsC W (hsub ha))
  have hmem := hker hA₀
  exact (fixed v).1 hmem

end Compact

/-- On a finite discrete space, sheaves with finite-dimensional stalks are compact. Since
each stalk is finitely generated, a map to a coproduct lands in finitely many summands. -/
theorem isHomCoproductCompact_of_finite {K : Type} [Finite K] (V : K → Q)
    (hV : ∀ k, Module.Finite ℚ (V k)) :
    IsHomCoproductCompact V := by
  intro J _ W _
  refine ⟨?_, ?_⟩
  · intro x y hxy
    refine DFinsupp.ext fun b => ?_
    rw [← toAddMonoid_comp_projC W V x b, ← toAddMonoid_comp_projC W V y b, hxy]
  · intro f
    have stalkwise (k : K) :
        ∃ A₀ : Finset J, ∀ A, A₀ ⊆ A → f k ≫ (epsC W A) k = f k := by
      obtain ⟨T, hT⟩ := (hV k).fg_top
      choose B hB using fun v : V k => exists_finset_epsC W k ((f k).hom v)
      refine ⟨T.biUnion B, fun A hA => ModuleCat.hom_ext (LinearMap.ext_on hT fun v hv => ?_)⟩
      exact hB v A ((Finset.subset_biUnion_of_mem B hv).trans hA)
    choose D hD using stalkwise
    have := Fintype.ofFinite K
    let A := Finset.univ.biUnion D
    have hf : f ≫ epsC W A = f :=
      funext fun k => hD k A (Finset.subset_biUnion_of_mem D (Finset.mem_univ k))
    refine ⟨∑ a ∈ A, DirectSum.of (fun i => V ⟶ W i) a (f ≫ projC W a), ?_⟩
    rw [map_sum]
    refine Eq.trans ?_ hf
    rw [epsC, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [DirectSum.toAddMonoid_of]
    exact Category.assoc f (projC W a) (Sigma.ι W a)

/-- On a discrete space, tensoring on the left with a sheaf `G` commutes with
coproducts. -/
theorem preservesCoproducts_tensorLeftPi {K : Type} (G : K → Q) (T : Type) :
    PreservesColimitsOfShape (Discrete T) (tensorLeft G) := by
  refine preservesColimitsOfShape_of_eval T _ fun k => ?_
  have hten : PreservesColimits (tensorLeft (G k)) :=
    (ihom.adjunction (G k)).leftAdjoint_preservesColimits
  have hev := preservesColimitsOfShape_eval (I := K) T k
  have key : PreservesColimitsOfShape (Discrete T)
      (Pi.eval (fun _ : K => Q) k ⋙ tensorLeft (G k)) := inferInstance
  exact key

/-- On a discrete space, tensoring on the right with a sheaf `G` commutes with
coproducts. -/
theorem preservesCoproducts_tensorRightPi {K : Type} (G : K → Q) (T : Type) :
    PreservesColimitsOfShape (Discrete T) (tensorRight G) := by
  refine preservesColimitsOfShape_of_eval T _ fun k => ?_
  have hten := preservesColimits_tensorRight (G k)
  have hev := preservesColimitsOfShape_eval (I := K) T k
  have key : PreservesColimitsOfShape (Discrete T)
      (Pi.eval (fun _ : K => Q) k ⋙ tensorRight (G k)) := inferInstance
  exact key

/-- If `U → V → W` is exact and `U`, `W` are finite-dimensional, then so is `V`. -/
theorem finite_of_ex {U V W : Q} {a : U ⟶ V} {b : V ⟶ W} (hab : Ex a b)
    [Module.Finite ℚ U] [Module.Finite ℚ W] : Module.Finite ℚ V := by
  have onRange : Function.Exact a.hom b.hom.rangeRestrict := by
    intro v
    rw [← hab v]
    exact ⟨fun e => congrArg Subtype.val e, fun e => Subtype.ext e⟩
  exact Module.Finite.of_exact (f := a.hom) (g := b.hom.rangeRestrict) onRange
    b.hom.surjective_rangeRestrict

/-- The sheaves with finite-dimensional stalks, i.e. the constructible ones, are a
triangulated subcategory. -/
instance isTriangulated_constructibleDisc (K : Type) [Fintype K] [DecidableEq K] :
    (disc K).constructible.IsTriangulated where
  exists_zero := by
    refine ⟨fun _ => ModuleCat.of ℚ PUnit.{1}, isZero_pi fun _ => ?_, fun _ => ?_⟩
    · exact ModuleCat.isZero_of_subsingleton _
    · exact inferInstanceAs (Module.Finite ℚ PUnit.{1})
  isStableUnderShiftBy _ := ⟨fun _ hG => hG⟩
  ext₂' T hT hfst hthd := (disc K).constructible.le_isoClosure _ fun k => by
    have := hfst k
    have := hthd k
    exact finite_of_ex (hT k).1

/-- Tensoring on the left with a sheaf on a discrete space is a triangulated functor. -/
theorem isTriangulated_tensorLeftPi (G : S → Q) :
    letI := trivCommShift (tensorLeft G)
    (tensorLeft G).IsTriangulated :=
  isTriangulated_of _ fun _ hdist t => exTri_whiskerLeft (hdist t) (G t)

/-- Tensoring on the right with a sheaf on a discrete space is a triangulated functor. -/
theorem isTriangulated_tensorRightPi (G : S → Q) :
    letI := trivCommShift (tensorRight G)
    (tensorRight G).IsTriangulated :=
  isTriangulated_of _ fun _ hdist t => exTri_whiskerRight (hdist t) (G t)

/-- The identity functor of `Shv(K)`, `K` discrete, is triangulated. -/
theorem isTriangulated_idPi (K : Type) :
    letI := trivCommShift (𝟭 (K → Q))
    (𝟭 (K → Q)).IsTriangulated :=
  isTriangulated_of _ fun _ hdist k => hdist k

/-- The renormalized category of a finite discrete `K` is `Shv(K)` itself, because every sheaf is
a sum of constructible ones. It carries the pointwise `⊗^*`, acts on itself, and
`un-ren = 𝟭`. -/
def renTensor (K : Type) [Fintype K] [DecidableEq K] :
    (disc K).RenormalizedTensor (disc K).tensorStar where
  Ren := K → Q
  monoidalShv := inferInstanceAs (MonoidalCategory (K → Q))
  curriedTensorIso := curriedTensorIsoTensorStar K
  action := selfLeftAction (K → Q)
  hasCoproducts := fun _ => ⟨fun _ => pi.hasColimit_of_hasColimit_comp_eval⟩
  preservesCoproducts_tensorLeft G T := preservesCoproducts_tensorLeftPi G T
  preservesCoproducts_tensorRight G T := preservesCoproducts_tensorRightPi G T
  commShift_tensorLeft := fun _ => trivCommShift _
  isTriangulated_tensorLeft G := isTriangulated_tensorLeftPi G
  commShift_tensorRight := fun _ => trivCommShift _
  isTriangulated_tensorRight G := isTriangulated_tensorRightPi G
  ins := ObjectProperty.ι _
  isCompact_ins M := isHomCoproductCompact_of_finite M.obj M.property
  tensor_constructible M N k := by
    have := M.property k
    have := N.property k
    exact inferInstanceAs (Module.Finite ℚ (TensorProduct ℚ (M.obj k) (N.obj k)))
  insTensor :=
    Functor.isoWhiskerLeft _ (Functor.uncurry.mapIso
      (curriedTensorIsoTensorStar K)) ≪≫ (ObjectProperty.liftCompιIso _ _ _).symm
  generates G hG := isZero_pi fun k => by
    refine (IsZero.iff_id_eq_zero _).2 (ModuleCat.hom_ext (LinearMap.ext fun v => ?_))
    show v = 0
    let w : ∀ l, G l := Function.update (fun l => (0 : G l)) k v
    have hv := congrArg (fun φ => (φ k).hom (1 : ℚ))
      (hG
        ⟨fun _ => ModuleCat.of ℚ ℚ,
          fun _ => inferInstanceAs (Module.Finite ℚ ℚ)⟩
        (fun l => ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ (G l) (w l))))
    simp [w] at hv
    exact hv.trans rfl
  unRen := 𝟭 _
  commShift_unRen := trivCommShift _
  isTriangulated_unRen := isTriangulated_idPi K
  preservesCoproducts_unRen := fun _ => inferInstance
  unRenMonoidal := inferInstanceAs (𝟭 (K → Q)).Monoidal
  insUnRen := Functor.rightUnitor _
  action_iso := NatIso.ofComponents
    (fun _ => NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by
      simp only [Iso.refl_hom, Category.id_comp]
      rfl))
    (fun _ => NatTrans.ext <| funext fun _ => by
      simp only [Iso.refl_hom, Category.id_comp]
      rfl)

/-- The two-point space: here `Shv^ren = Shv`, monoidal under `⊗^*` and a module over itself.
Catalogue: rt-con-monoidal-module-structures-shv-ren-shv. -/
def twoPointRenTensor :
    (disc (Fin 2)).RenormalizedTensor (disc (Fin 2)).tensorStar :=
  renTensor (Fin 2)

end RT.Witnesses.AlgebraicGeometry.Perverse.SingularSupport.Betti.Duality
