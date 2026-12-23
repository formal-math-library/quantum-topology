import Canon.Lemmas.StatementNotions.PLBlobMaps.Functoriality
import Canon.StatementNotions.PLHomeoGroup.Algebra
import Canon.StatementNotions.PLHomeoGluing
import Canon.StatementNotions.PLHomeoGroup.Sanity

/-!
# Tests for gluing homeomorphisms

* A homeomorphism induces one of the glued manifolds if and only if the gluings are compatible with
  it on the boundary.  The gluing map takes the chain of a family to the one of the family that it
  induces, and this determines the map.
* Nothing is lost by gluing, gluing twice is gluing once along both seams, and products of chains go
  to products.
* If two intervals are glued to one, then a reflection that exchanges the two glued ends induces the
  reflection of the interval.  A translation that exchanges the intervals is not compatible.
* If the ends of an interval are glued, then no homeomorphism of the interval induces the half turn
  of the circle.
* Gluing commutes with the action of single homeomorphisms on the blob complex.
-/

noncomputable section

namespace PLBlob.HomeoGluingSanity

open CategoryTheory Function Opposite Set PLManifoldSanity HomeoGroupSanity
open StatementNotions.ChainPairing

universe w

variable {k : ℕ} {X X' Y Y' : Manifold (k + 1)} {g : Gluing X X'} {g' : Gluing Y Y'}
  {φ : PLHomeo X.boundary.carrier Y.boundary.carrier}
  {φ' : PLHomeo X'.boundary.carrier Y'.boundary.carrier} {j : ℕ}

/-! ### The induced family -/

/-- The family `f` of homeomorphisms from `X` to `Y` **induces** the family `f'` of homeomorphisms
between the glued manifolds. -/
def Induces (g : Gluing X X') (g' : Gluing Y Y') (f : Family X Y φ j) (f' : Family X' Y' φ' j) :
    Prop :=
  ∀ t x, f'.homeo t (g.proj x) = g'.proj (f.homeo t x)

/-- If the gluings are compatible, then every family induces exactly one. -/
theorem existsUnique_induces (h : g.IsCompatible g' φ φ') (f : Family X Y φ j) :
    ∃! f' : Family X' Y' φ' j, Induces g g' f f' := by
  have hb (t) := EquivLike.bijective (f.homeo t)
  let σ : (homeoSimplices X' Y' φ').obj (op (SimplexCategory.mk j)) :=
    homeoSimplices.mk (fun t => Gluing.descend g g' (f.homeo t))
      (h.isPLFamily_descend hb f.homeo_incl f.isPL)
      (fun t => h.bijective_descend (hb t) (f.homeo_incl t)) fun t =>
        h.descend_incl (hb t) (f.homeo_incl t)
  have hσ (t x) : ((Family.equiv X' Y' φ' j).symm σ).homeo t (g.proj x) = g'.proj (f.homeo t x) :=
    congr(homeoSimplices.eval $((Family.equiv X' Y' φ' j).apply_symm_apply σ) t (g.proj x)).trans
      (h.descend_proj (hb t) (f.homeo_incl t) x)
  refine ⟨_, hσ, fun f' hf' => (Family.equiv X' Y' φ' j).injective (homeoSimplices.ext ?_)⟩
  exact funext fun t => funext <| g.proj_surjective.forall.2 fun x => (hf' t x).trans (hσ t x).symm

/-- **Compatible gluings**: a homeomorphism `f` from `X` to `Y` induces one of the glued manifolds
if and only if the gluings are compatible with it on the boundary. -/
theorem isCompatible_iff (f : X.Homeo Y) : g.IsCompatible g' f.boundary φ' ↔
    ∃ f' : X'.Homeo Y', f'.boundary = φ' ∧ ∀ x, f' (g.proj x) = g'.proj (f x) := by
  constructor
  · intro h
    obtain ⟨f', hf', -⟩ := existsUnique_induces h (Family.point f rfl)
    exact ⟨f'.homeo default, f'.boundary_eq _, hf' default⟩
  · rintro ⟨f', rfl, hf⟩
    have hf (x : X.boundary) : g'.proj (Y.incl (f.boundary x)) = f' (g.proj (X.incl x)) :=
      (hf _).symm
    exact ⟨fun x y => by rw [hf, hf, (EquivLike.injective f').eq_iff], fun x z hxz => by
      rw [hf, hxz]; rfl⟩

/-- The homeomorphism `φ'` exists, and is unique, if and only if `f` matches the points that are
glued to each other. -/
theorem existsUnique_isCompatible_iff (f : X.Homeo Y) :
    (∃! φ', g.IsCompatible g' f.boundary φ') ↔
      ∀ x y, g'.proj (f x) = g'.proj (f y) ↔ g.proj x = g.proj y := by
  constructor
  · rintro ⟨φ', h, -⟩ x y
    obtain ⟨f', -, hf⟩ := (isCompatible_iff f).1 h
    rw [← hf, ← hf, (EquivLike.injective f').eq_iff]
  · intro h
    have hd (x) : Gluing.descend g g' f (g.proj x) = g'.proj (f x) :=
      (h _ _).2 (surjInv_eq g.proj_surjective _)
    have hPL : IsPLFamily fun _ : stdSimplex ℝ (Fin 1) => Gluing.descend g g' f := by
      refine isPL_of_comp_prodMap X.isCompact X.isLocallyCube g.isPL_proj g.proj_surjective ?_
      simp only [hd]
      exact (g'.isPL_proj.comp f.isPL).isPLFamily
    obtain ⟨f', hf'⟩ := PLTopology.exists_homeo_of_bijective (isPL_apply hPL default)
      ⟨g.proj_surjective.forall₂.2 fun x y hxy => by rwa [hd, hd, h] at hxy,
        g'.proj_surjective.forall.2 fun y => by
          obtain ⟨x, rfl⟩ := EquivLike.surjective f y
          exact ⟨g.proj x, hd x⟩⟩
    have hc := (isCompatible_iff f).2 ⟨f', rfl, fun x => (congrFun hf' _).trans (hd x)⟩
    refine ⟨_, hc, fun φ'' h' => PLHomeo.ext fun z => Y'.incl_injective ?_⟩
    obtain ⟨x, hx⟩ := g.proj_surjective (X'.incl z)
    obtain ⟨x, rfl⟩ := g.mem_range_incl_of_proj ⟨z, hx.symm⟩
    exact (h'.proj_eq x z hx).symm.trans (hc.proj_eq x z hx)

variable (K : Type w) [CommRing K] (h : g.IsCompatible g' φ φ')
include h

/-- **The value** of the gluing map: the chain of a family goes to the one of the family that it
induces. -/
theorem homeoChainsMap_chain {f : Family X Y φ j} {f' : Family X' Y' φ' j}
    (hf : Induces g g' f f') : ((h.homeoChainsMap K).f j).hom (f.chain K) = f'.chain K := by
  refine (chainComplexMap_simplexChain K _ _).trans ?_
  refine congrArg (simplexChain K) (ULift.ext _ _ (homeoSimplices.ext (funext fun t => funext ?_)))
  exact g.proj_surjective.forall.2 fun x =>
    (h.descend_proj (EquivLike.bijective (f.homeo t)) (f.homeo_incl t) x).trans (hf t x).symm

/-- A single homeomorphism goes to the one that it induces. -/
theorem homeoChainsMap_single {f : X.Homeo Y} {f' : X'.Homeo Y'}
    (hf : ∀ x, f' (g.proj x) = g'.proj (f x)) (h₁ h₂) :
    ((h.homeoChainsMap K).f 0).hom (homeoChains.single K f h₁) = homeoChains.single K f' h₂ :=
  homeoChainsMap_chain K h (f := .point f (PLHomeo.ext fun x => Y.incl_injective (h₁ x)))
    (f' := .point f' (PLHomeo.ext fun x => Y'.incl_injective (h₂ x))) fun _ => hf

/-- **No other map** has these values. -/
theorem eq_homeoChainsMap {F : homeoChains K X Y φ ⟶ homeoChains K X' Y' φ'}
    (hF : ∀ (j : ℕ) (f : Family X Y φ j) (f' : Family X' Y' φ' j), Induces g g' f f' →
      (F.f j).hom (f.chain K) = f'.chain K) : F = h.homeoChainsMap K := by
  ext j : 1
  obtain ⟨b, hb⟩ := exists_basis (X := X) (Y := Y) (φ := φ) K j
  refine ModuleCat.hom_ext (b.ext fun f => ?_)
  obtain ⟨f', hf', -⟩ := existsUnique_induces h f
  rw [hb, hF j f f' hf', homeoChainsMap_chain K h hf']

/-- Nothing is lost by gluing. -/
theorem injective_homeoChainsMap (j : ℕ) : Injective ((h.homeoChainsMap K).f j).hom := by
  obtain ⟨b, hb⟩ := exists_basis (X := X) (Y := Y) (φ := φ) K j
  obtain ⟨b', hb'⟩ := exists_basis (X := X') (Y := Y') (φ := φ') K j
  choose u hu _ using fun f : Family X Y φ j => existsUnique_induces h f
  have hinj : Injective u := fun f₁ f₂ h₁₂ => by
    refine (Family.equiv X Y φ j).injective (homeoSimplices.ext (funext fun t => funext ?_))
    intro x
    show f₁.homeo t x = f₂.homeo t x
    have hx : g'.proj (f₁.homeo t x) = g'.proj (f₂.homeo t x) := by rw [← hu, ← hu, h₁₂]
    by_contra hne
    obtain ⟨y, hy⟩ := mem_range_incl_of_proj_eq g' hx hne
    obtain ⟨z, rfl⟩ := EquivLike.surjective φ y
    obtain rfl : X.incl z = x := EquivLike.injective (f₁.homeo t) ((f₁.homeo_incl t z).trans hy)
    exact hne ((f₁.homeo_incl t z).trans (f₂.homeo_incl t z).symm)
  have he : ((h.homeoChainsMap K).f j).hom =
      b'.repr.symm.toLinearMap ∘ₗ Finsupp.lmapDomain K K u ∘ₗ b.repr.toLinearMap :=
    b.ext fun f => by
      rw [hb, homeoChainsMap_chain K h (hu f), ← hb, ← hb']
      simp
  rw [he]
  exact b'.repr.symm.injective.comp ((Finsupp.mapDomain_injective hinj).comp b.repr.injective)

/-- **Gluing twice** is gluing once along both seams. -/
theorem homeoChainsMap_comp {X'' Y'' : Manifold (k + 1)} {g₁ : Gluing X' X''} {g₁' : Gluing Y' Y''}
    {g₂ : Gluing X X''} {g₂' : Gluing Y Y''} {φ''} (h₁ : g₁.IsCompatible g₁' φ' φ'')
    (h₂ : g₂.IsCompatible g₂' φ φ'') (hg : g₂.proj = g₁.proj ∘ g.proj)
    (hg' : g₂'.proj = g₁'.proj ∘ g'.proj) :
    h.homeoChainsMap K ≫ h₁.homeoChainsMap K = h₂.homeoChainsMap K :=
  eq_homeoChainsMap K h₂ fun j f f'' hf => by
    obtain ⟨f', hf', -⟩ := existsUnique_induces h f
    have hf'' : Induces g₁ g₁' f' f'' := fun t => g.proj_surjective.forall.2 fun x => by
      rw [hf', ← comp_apply (f := g₁.proj), ← hg, hf, hg', comp_apply]
    exact (congrArg ((h₁.homeoChainsMap K).f j).hom (homeoChainsMap_chain K h hf')).trans
      (homeoChainsMap_chain K h₁ hf'')

omit h in
/-- If nothing is glued, then every chain goes to itself. -/
theorem homeoChainsMap_eq_id {g : Gluing X X} {g' : Gluing Y Y} (h : g.IsCompatible g' φ φ)
    (hg : g.proj = id) (hg' : g'.proj = id) : h.homeoChainsMap K = 𝟙 _ :=
  (eq_homeoChainsMap K h fun j f f' hf => by
    obtain rfl : f' = f := (existsUnique_induces h f).unique hf fun t x => by rw [hg, hg']; rfl
    rfl).symm

omit h in
open homeoSimplices in
/-- **Composition**: the gluing map takes products of chains to products. -/
theorem isMonHom_homeoChainsMap {g : Gluing X X'} (h : g.IsCompatible g 1 1) :
    IsMonHom (h.homeoChainsMap K) :=
  have hp {j} (σ : (homeoSimplices X X 1).obj j) (t) (x : X) :
      Gluing.descend g g (eval σ t) (g.proj x) = g.proj (eval σ t x) :=
    h.descend_proj (bijective_eval σ t) (eval_incl σ t) x
  let F : homeoMonoid X ⟶ homeoMonoid X' :=
    { app _ := MonCat.ofHom
        { toFun σ := mk (fun t => Gluing.descend g g (eval σ t))
            (h.isPLFamily_descend (bijective_eval σ) (eval_incl σ) (isPLFamily_eval σ))
            (fun t => h.bijective_descend (bijective_eval σ t) (eval_incl σ t))
            (fun t => h.descend_incl (bijective_eval σ t) (eval_incl σ t))
          map_one' := ext <| funext fun t => funext <| g.proj_surjective.forall.2 (hp 1 t)
          map_mul' σ τ := ext <| funext fun t => funext <| g.proj_surjective.forall.2 fun x =>
            (hp (σ * τ) t x).trans ((hp σ t _).symm.trans (congrArg _ (hp τ t x).symm)) }
      naturality _ _ _ := rfl }
  ((StatementNotions.SimplicialMonoid.chainAlgebra.{0, w} K).map F).isMonHom_hom

omit h

/-! ### Two intervals glued to one -/

/-- The reflection `x ↦ c - x` of a set of points with coordinates. -/
def reflect (c : ℝ) {m : ℕ} {P : Set (Fin m → ℝ)} (h : ∀ x ∈ P, (fun _ => c) - x ∈ P) :
    PLHomeo P P :=
  let a : (Fin m → ℝ) →ᵃ[ℝ] (Fin m → ℝ) := AffineMap.const ℝ _ (fun _ => c) - AffineMap.id ℝ _
  have hc : Continuous a := a.continuous_of_finiteDimensional
  .ofAffine a a hc hc (fun x => h x) (fun x => h x) (fun x _ => sub_sub_cancel _ x)
    fun x _ => sub_sub_cancel _ x

/-- The reflection `x ↦ 1 - x` of the unit cube. -/
def reflectCube (m : ℕ) : (cubeManifold m).Homeo (cubeManifold m) :=
  reflect 1 fun _ hx => ⟨fun i => sub_nonneg.2 (hx.2 i), fun i => sub_le_self _ (hx.1 i)⟩

/-- The reflection `x ↦ 3 - x` of the intervals `[0, 1]` and `[2, 3]`. -/
def reflectTwo : twoIntervalsManifold.Homeo twoIntervalsManifold :=
  reflect 3 fun x hx => hx.symm.imp
    (fun h => ⟨fun i => sub_nonneg.2 (h.2 i), fun i => by
      have : 2 ≤ x i := h.1 i
      show 3 - x i ≤ 1
      linarith⟩)
    fun h => ⟨fun i => by
      have : x i ≤ 1 := h.2 i
      show 2 ≤ 3 - x i
      linarith, fun i => sub_le_self _ (h.1 i)⟩

theorem reflectCube_join (x : twoIntervalsManifold) :
    reflectCube 1 (joinIntervals.proj x) = joinIntervals.proj (reflectTwo x) := by
  refine Subtype.ext (funext fun _ => ?_)
  show 1 - join (x.1 0) = join (3 - x.1 0)
  have h1 := join_cases x.2
  have h2 : _ ∨ _ := join_cases (reflectTwo x).2
  change 0 ≤ 3 - x.1 0 ∧ 3 - x.1 0 ≤ 1 ∧ join (3 - x.1 0) = 2⁻¹ * (3 - x.1 0) ∨
    2 ≤ 3 - x.1 0 ∧ 3 - x.1 0 ≤ 3 ∧ join (3 - x.1 0) = 2⁻¹ * (3 - x.1 0 + -1) at h2
  rcases h1 with ⟨a, b, h⟩ | ⟨a, b, h⟩ <;> rcases h2 with ⟨c, d, h'⟩ | ⟨c, d, h'⟩ <;> rw [h, h'] <;>
    linarith

/-- **The glued points may be exchanged**: if the ends `1` and `2` of the intervals `[0, 1]` and
`[2, 3]` are glued, then the reflection `x ↦ 3 - x` induces the reflection of the interval. -/
theorem exists_isCompatible_reflect :
    ∃ h : joinIntervals.IsCompatible joinIntervals reflectTwo.boundary (reflectCube 1).boundary,
      ((h.homeoChainsMap K).f 0).hom ((Family.point reflectTwo rfl).chain K) =
        (Family.point (reflectCube 1) rfl).chain K :=
  have h := (isCompatible_iff reflectTwo).2 ⟨reflectCube 1, rfl, reflectCube_join⟩
  ⟨h, homeoChainsMap_chain K h fun _ => reflectCube_join⟩

/-- **Not compatible**: the translation that exchanges the two intervals does not match the glued
points. -/
theorem exists_not_isCompatible : ∃ f : twoIntervalsManifold.Homeo twoIntervalsManifold,
    ∀ φ', ¬joinIntervals.IsCompatible joinIntervals f.boundary φ' := by
  obtain ⟨i, j, h, hi, hj⟩ := exists_isSum
  obtain ⟨s, hs, hsi, hsj⟩ := PLTopology.IsSum.exists_desc h h.isPL_right h.isPL_left
  have hss (z) : s (s z) = z := by
    rcases PLTopology.IsSum.exists_left_or_right h z with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> simp [hsi, hsj]
  let f : twoIntervalsManifold.Homeo twoIntervalsManifold :=
    ⟨⟨⟨s, s, hss, hss⟩, hs.continuous, hs.continuous⟩, hs, hs⟩
  refine ⟨f, fun φ' hφ => ?_⟩
  obtain ⟨f', -, hf'⟩ := (isCompatible_iff f).1 hφ
  -- the ends `1` and `2` are glued, and go to `3` and `0`
  let p : cubeManifold 1 := ⟨fun _ => 1, fun _ => zero_le_one, fun _ => le_rfl⟩
  let q : cubeManifold 1 := ⟨fun _ => 0, fun _ => le_rfl, fun _ => zero_le_one⟩
  have hpq : joinIntervals.proj (i p) = joinIntervals.proj (j q) := by
    refine Subtype.ext (funext fun _ => ?_)
    show join ((i p).1 (0 : Fin 1)) = join ((j q).1 (0 : Fin 1))
    rw [hi, hj]
    norm_num [join, p, q]
  have h' := (hf' (i p)).symm.trans ((congrArg f' hpq).trans (hf' (j q)))
  have h'' : join ((s (i p)).1 (0 : Fin 1)) = join ((s (j q)).1 (0 : Fin 1)) :=
    congrFun (congrArg Subtype.val h') (0 : Fin 1)
  rw [hsi, hsj, hi, hj] at h''
  norm_num [join, p, q] at h''

/-! ### An interval closed up to a circle -/

/-- **Not every homeomorphism** comes from gluing: if the ends of an interval are glued, then no
homeomorphism of the interval that fixes them induces the half turn of the circle. -/
theorem notMem_range_homeoChainsMap : ∃ he,
    (Family.point (φ := 1) (reflectCube 2).boundary he).chain ℤ ∉
      range ((closeUp.isCompatible_one.homeoChainsMap ℤ).f 0).hom := by
  classical
  have he : (reflectCube 2).boundary.boundary = 1 :=
    PLHomeo.ext fun x => ((isEmpty_boundary_boundary (cubeManifold 2)).false x).elim
  have h := closeUp.isCompatible_one
  refine ⟨he, ?_⟩
  rintro ⟨c, hc⟩
  obtain ⟨b, hb⟩ := exists_basis (X := cubeManifold 1) (Y := cubeManifold 1) (φ := 1) ℤ 0
  obtain ⟨b', hb'⟩ := exists_basis (X := (cubeManifold 2).boundary) (Y := (cubeManifold 2).boundary)
    (φ := 1) ℤ 0
  have h0 : b'.coord (Family.point (reflectCube 2).boundary he) ∘ₗ ((h.homeoChainsMap ℤ).f 0).hom =
      0 := by
    refine b.ext fun f => ?_
    obtain ⟨f', hf', -⟩ := existsUnique_induces h f
    rw [LinearMap.comp_apply, hb, homeoChainsMap_chain ℤ h hf', ← hb', Module.Basis.coord_apply,
      b'.repr_self]
    refine Finsupp.single_eq_of_ne fun h' => ?_
    subst h'
    -- `f` fixes the ends, but the half turn moves their common image
    obtain ⟨s⟩ : Nonempty (cubeManifold 1).boundary := ⟨start⟩
    have h1 : path (((cubeManifold 1).incl s).1 (0 : Fin 1)) 0 = 0 := by
      obtain ⟨i, hi⟩ := (range_incl_cubeManifold _).1 (mem_range_self s)
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
      rcases hi with hi | hi <;> rw [hi] <;> norm_num [path, pathFst]
    have h2 := (hf' default ((cubeManifold 1).incl s)).trans (congrArg _ (f.homeo_incl default s))
    have h3 : 1 - path (((cubeManifold 1).incl s).1 (0 : Fin 1)) 0 =
      path (((cubeManifold 1).incl s).1 (0 : Fin 1)) 0 := congr(($h2).1 (0 : Fin 2))
    norm_num [h1] at h3
  have h1 := congr($h0 c)
  rw [LinearMap.comp_apply, hc, ← hb'] at h1
  simp at h1

/-! ### The blob complex -/

/-- The homeomorphism `f` carries the blobs, the fields and their labels along. -/
def blobMap {S : SystemOfFields (k + 1)} {K : Type w} [CommRing K] (U : LocalRelations S K)
    (f : X.Homeo Y) (C : Set (S.Field X.boundary)) :
    U.blobComplex C ⟶ U.blobComplex (S.map f.boundary '' C) :=
  U.push (.homeo f) fun x hx => ⟨S.map f x, S.restricts_map f x, S.bd x, hx, (S.bd_map f x).symm⟩

/-- **The blob complex**: to apply a single homeomorphism and glue is to glue and apply its image
under the gluing map. -/
theorem exists_single_and_blobMap_comp_glue {K : Type w} [CommRing K] (h : g.IsCompatible g' φ φ')
    (f : X.Homeo Y) (hf) : ∃ (f' : X'.Homeo Y') (hf' : _),
      ((h.homeoChainsMap K).f 0).hom (homeoChains.single K f hf) = homeoChains.single K f' hf' ∧
        ∀ (S : SystemOfFields (k + 1)) (U : LocalRelations S K) (C C' h₁ h₂),
          blobMap U f C ≫ U.glue g' h₁ = U.glue g h₂ ≫ blobMap U f' C' := by
  obtain rfl : f.boundary = φ := PLHomeo.ext fun x => Y.incl_injective (hf x)
  obtain ⟨f', rfl, hf'⟩ := (isCompatible_iff f).1 h
  exact ⟨f', fun _ => rfl, homeoChainsMap_single K h hf' _ _, fun S U C C' h₁ h₂ =>
    LocalRelations.push_comp_push_eq (h := .homeo f) (h' := .glue g' (.homeo (.refl _)))
      (k := .glue g (.homeo (.refl _))) (k' := .homeo f') (funext fun x => (hf' x).symm) _ _ _ _⟩

end PLBlob.HomeoGluingSanity

end
