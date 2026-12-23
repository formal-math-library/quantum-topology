/-
The complexes of chains on the moduli spaces of surfaces.
-/
import Canon.CategoryTheory.Linear.DGSymmetricMonoidal.Module
import Canon.Lemmas.StatementNotions.OpenModuli.DetSystem
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.FaceSums
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.Small
import Mathlib.Algebra.Module.Shrink

/-!
# Chains on the moduli spaces of surfaces

A chain on a moduli space of surfaces with coefficients in a graded local system is a combination of
singular simplices with sections of the local system over them.

## Main definitions

* `StatementNotions.OpenModuli.LocalSystem`: the graded local systems on a moduli space.
* `StatementNotions.OpenModuli.TwistedSimplex`: singular simplices with sections.
* `StatementNotions.OpenModuli.SurfaceChains`: the chains.
* `StatementNotions.OpenModuli.SurfaceChains.boundary`: their boundary map.
* `StatementNotions.OpenModuli.moduliComplex`: the complexes of chains.
-/

open CategoryTheory ChainFactorization Finsupp Function Opposite
open scoped DirectSum

universe u

noncomputable section

namespace StatementNotions.OpenModuli

variable {L K : Type u} [CommRing K] {α β : OpenClosedBoundary L}

/-- The graded local systems over `K` on the moduli space of surfaces from `α` to `β`: they have
sections over the singular simplices, which every map of simplices pulls back bijectively. -/
abbrev LocalSystem (K : Type u) [CommRing K] (α β : OpenClosedBoundary L) : Type _ :=
  {E : (ModuliSimplex α β)ᵒᵖ ⥤ GradedObject ℤ (ModuleCat.{u} K) //
    ∀ {X Y : ModuliSimplex α β} (f : X ⟶ Y) (e : ℤ), Bijective (E.map f.op e)}

/-- The local system `det^d` on the moduli space of surfaces from `α` to `β`, without closed
boundaries. -/
def det (K : Type u) [CommRing K] (d : ℤ) (α β : OpenBoundary L) : LocalSystem K α.1 β.1 :=
  ⟨detSystem K d α.1 β.1, bijective_detSystem_map⟩

/-- A singular simplex of dimension `n` of the moduli space of surfaces from `α` to `β`, with a
section of degree `e` of the local system `E` over it. -/
abbrev TwistedSimplex (E : LocalSystem K α β) (n : ℕ) (e : ℤ) : Type _ :=
  (X : OpenClosedFamily α β n) × E.1.obj (op X.simplex) e

variable {E : LocalSystem K α β} {m n : ℕ} {e : ℤ}

namespace TwistedSimplex

/-- The pullback along a map of the vertices of simplices. -/
def comap (θ : Fin (m + 1) → Fin (n + 1)) (x : TwistedSimplex E n e) : TwistedSimplex E m e :=
  ⟨x.1.comap θ, E.1.map (ModuliSimplex.proj θ x.1).op e x.2⟩

/-- The families of surfaces are isomorphic, and the isomorphism respects the sections. -/
def IsIso (x y : TwistedSimplex E n e) : Prop :=
  ∃ f : x.1.simplex ⟶ y.1.simplex, f.1.1 = id ∧ E.1.map f.op e y.2 = x.2

theorem isIso_comap {k : ℕ} {X : OpenClosedFamily α β m} {Y : OpenClosedFamily α β n}
    (θ : Fin (k + 1) → Fin (m + 1)) (f : X.simplex ⟶ Y.simplex) (t : E.1.obj (op Y.simplex) e) :
    IsIso (comap θ (⟨X, E.1.map f.op e t⟩ : TwistedSimplex E m e)) (comap (f.1.1 ∘ θ) ⟨Y, t⟩) := by
  simp only [IsIso, comap]
  exact ModuliSimplex.exists_map_proj E.1 θ f t

end TwistedSimplex

variable (E) in
/-- The relations between singular simplices with sections as chains: isomorphic ones are equal,
degenerate ones are zero, and they are linear in the section. -/
def chainRelations : Submodule K ((Σ n e, TwistedSimplex E n e) →₀ K) :=
  .span K ({v | ∃ (n : ℕ) (e : ℤ) (x y : TwistedSimplex E n e), x.IsIso y ∧
      v = .single ⟨n, e, x⟩ 1 - .single ⟨n, e, y⟩ 1} ∪
    {v | ∃ (n : ℕ) (e : ℤ) (i : Fin (n + 1)) (x : TwistedSimplex E n e),
      v = .single ⟨n + 1, e, x.comap i.predAbove⟩ 1} ∪
    {v | ∃ n e X s t, ∃ r : K, v = .single ⟨n, e, X, r • s + t⟩ 1 -
      (r • .single ⟨n, e, X, s⟩ 1 + .single ⟨n, e, X, t⟩ 1)})

instance : Small.{u} (((Σ n e, TwistedSimplex E n e) →₀ K) ⧸ chainRelations E) :=
  OpenClosedFamily.small_quotient_finsupp _ fun {n e X Y _} h s =>
    let f : X.simplex ⟶ Y.simplex :=
      ⟨(id, _), h.trans (OpenClosedFamily.isIso_of_eq Y.comap_id.symm)⟩
    let ⟨t, ht⟩ := (E.2 f e).2 s
    ⟨t, Submodule.subset_span (.inl (.inl ⟨n, e, ⟨X, s⟩, ⟨Y, t⟩, ⟨f, rfl, ht⟩, rfl⟩))⟩

variable (E) in
/-- The chains on the moduli space of surfaces from `α` to `β` with coefficients in the local system
`E`: combinations of singular simplices with sections. -/
def SurfaceChains : Type u :=
  Shrink.{u} (((Σ n e, TwistedSimplex E n e) →₀ K) ⧸ chainRelations E)

instance : AddCommGroup (SurfaceChains E) := Shrink.instAddCommGroup

instance : Module K (SurfaceChains E) := Shrink.instModule

variable (E) in
/-- The chain of a combination of singular simplices with sections. -/
def SurfaceChains.mk : ((Σ n e, TwistedSimplex E n e) →₀ K) →ₗ[K] SurfaceChains E :=
  (Shrink.linearEquiv K _).symm.toLinearMap ∘ₗ (chainRelations E).mkQ

/-- A singular simplex with a section as a chain. -/
def surfaceChain (x : TwistedSimplex E n e) : SurfaceChains E := .mk E (.single ⟨n, e, x⟩ 1)

namespace SurfaceChains

theorem mk_eq_mk {a b : (Σ n e, TwistedSimplex E n e) →₀ K} :
    mk E a = mk E b ↔ a - b ∈ chainRelations E :=
  (Shrink.linearEquiv K _).symm.injective.eq_iff.trans (Submodule.Quotient.eq _)

theorem mk_surjective : Surjective (mk E) :=
  (Shrink.linearEquiv K _).symm.surjective.comp (Submodule.mkQ_surjective _)

theorem surfaceChain_eq_of_isIso {x y : TwistedSimplex E n e} (h : x.IsIso y) :
    surfaceChain x = surfaceChain y :=
  mk_eq_mk.2 (Submodule.subset_span (.inl (.inl ⟨n, e, x, y, h, rfl⟩)))

theorem surfaceChain_degenerate (i : Fin (n + 1)) (x : TwistedSimplex E n e) :
    surfaceChain (x.comap i.predAbove) = 0 := by
  refine (mk_eq_mk.2 ?_).trans (map_zero (mk E))
  rw [sub_zero]
  exact Submodule.subset_span (.inl (.inr ⟨n, e, i, x, rfl⟩))

theorem surfaceChain_smul_add (X : OpenClosedFamily α β n) (r : K)
    (s t : E.1.obj (op X.simplex) e) : surfaceChain (⟨X, r • s + t⟩ : TwistedSimplex E n e) =
      r • surfaceChain ⟨X, s⟩ + surfaceChain ⟨X, t⟩ := by
  rw [surfaceChain, surfaceChain, surfaceChain, ← map_smul, ← map_add, mk_eq_mk]
  exact Submodule.subset_span (.inr ⟨n, e, X, s, t, r, rfl⟩)

variable {M : Type*} [AddCommGroup M] [Module K M]

/-- The map of chains that a function on simplices with sections gives. -/
def lift (f : (Σ n e, TwistedSimplex E n e) → M)
    (h : chainRelations E ≤ LinearMap.ker (linearCombination K f)) : SurfaceChains E →ₗ[K] M :=
  Submodule.liftQ _ _ h ∘ₗ (Shrink.linearEquiv K _).toLinearMap

theorem lift_surfaceChain {f : (Σ n e, TwistedSimplex E n e) → M}
    (h : chainRelations E ≤ LinearMap.ker (linearCombination K f)) (x : TwistedSimplex E n e) :
    lift f h (surfaceChain x) = f ⟨n, e, x⟩ := by
  refine (congrArg (Submodule.liftQ _ _ h) ((Shrink.linearEquiv K _).apply_symm_apply _)).trans ?_
  rw [Submodule.mkQ_apply, Submodule.liftQ_apply, linearCombination_single, one_smul]

theorem hom_ext {f g : SurfaceChains E →ₗ[K] M}
    (h : ∀ {n e} (x : TwistedSimplex E n e), f (surfaceChain x) = g (surfaceChain x)) : f = g := by
  have key : f ∘ₗ mk E = g ∘ₗ mk E := lhom_ext' fun ⟨n, e, x⟩ => LinearMap.ext_ring (h x)
  exact LinearMap.ext (mk_surjective.forall.2 fun x => LinearMap.congr_fun key x)

section Boundary

theorem surfaceChain_comap_map {k : ℕ} {X : OpenClosedFamily α β m} {Y : OpenClosedFamily α β n}
    (θ : Fin (k + 1) → Fin (m + 1)) (f : X.simplex ⟶ Y.simplex) (t : E.1.obj (op Y.simplex) e) :
    surfaceChain (TwistedSimplex.comap θ (⟨X, E.1.map f.op e t⟩ : TwistedSimplex E m e)) =
      surfaceChain (TwistedSimplex.comap (f.1.1 ∘ θ) ⟨Y, t⟩) :=
  surfaceChain_eq_of_isIso (TwistedSimplex.isIso_comap θ f t)

theorem surfaceChain_comap_comap {k : ℕ} (θ : Fin (m + 1) → Fin (n + 1))
    (θ' : Fin (k + 1) → Fin (m + 1)) (x : TwistedSimplex E n e) :
    surfaceChain ((x.comap θ).comap θ') = surfaceChain (x.comap (θ ∘ θ')) :=
  surfaceChain_comap_map θ' (ModuliSimplex.proj θ x.1) x.2

theorem surfaceChain_comap_eq_zero (x : TwistedSimplex E n e) (θ : Fin (m + 1) → Fin (n + 1))
    (k : Fin m) (h : θ k.castSucc = θ k.succ) : surfaceChain (x.comap θ) = 0 := by
  obtain _ | m := m
  · exact k.elim0
  have hθ : θ = (θ ∘ k.succ.succAbove) ∘ k.predAbove := funext fun a => by
    by_cases ha : a = k.succ
    · rw [ha, comp_apply, comp_apply, Fin.predAbove_succ_self, ← h]
      simp
    · rw [comp_apply, comp_apply, Fin.succ_succAbove_predAbove ha]
  rw [hθ, ← surfaceChain_comap_comap, surfaceChain_degenerate]

theorem surfaceChain_map_smul_add {X : OpenClosedFamily α β m} {Y : OpenClosedFamily α β n}
    (f : X.simplex ⟶ Y.simplex) (r : K) (s t : E.1.obj (op Y.simplex) e) :
    surfaceChain (⟨X, E.1.map f.op e (r • s + t)⟩ : TwistedSimplex E m e) =
      r • surfaceChain ⟨X, E.1.map f.op e s⟩ + surfaceChain ⟨X, E.1.map f.op e t⟩ := by
  rw [map_add, map_smul, surfaceChain_smul_add]

/-- The signed sum of the faces of a simplex. -/
def faceSum : (Σ n e, TwistedSimplex E n e) → SurfaceChains E
  | ⟨0, _⟩ => 0
  | ⟨n + 1, _, x⟩ => ∑ i : Fin (n + 2), (-1 : K) ^ (i : ℕ) • surfaceChain (x.comap i.succAbove)

theorem faceSum_eq_of_isIso {x y : TwistedSimplex E n e} (h : x.IsIso y) :
    faceSum ⟨n, e, x⟩ = faceSum ⟨n, e, y⟩ := by
  cases n with
  | zero => rfl
  | succ n =>
    obtain ⟨X, s⟩ := x
    obtain ⟨f, hf, rfl⟩ : ∃ f : X.simplex ⟶ y.1.simplex, f.1.1 = id ∧ E.1.map f.op e y.2 = s := h
    refine Finset.sum_congr rfl fun i _ => congrArg _ ((surfaceChain_comap_map _ f y.2).trans ?_)
    rw [hf, id_comp]

theorem faceSum_comap_predAbove (i : Fin (n + 1)) (x : TwistedSimplex E n e) :
    faceSum ⟨n + 1, e, x.comap i.predAbove⟩ = 0 := by
  refine Eq.trans ?_ (sum_faces_degenerate (K := K) (fun θ => surfaceChain (x.comap θ))
    (fun θ k => surfaceChain_comap_eq_zero x θ k) i)
  exact Finset.sum_congr rfl fun j _ => congrArg _ (surfaceChain_comap_comap _ _ x)

theorem faceSum_smul_add (X : OpenClosedFamily α β n) (r : K) (s t : E.1.obj (op X.simplex) e) :
    faceSum ⟨n, e, X, r • s + t⟩ = r • faceSum ⟨n, e, X, s⟩ + faceSum ⟨n, e, X, t⟩ := by
  cases n with
  | zero => simp [faceSum]
  | succ n =>
    rw [faceSum, faceSum, faceSum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_comm r, ← smul_add]
    simp only [TwistedSimplex.comap]
    rw [surfaceChain_map_smul_add]

theorem chainRelations_le_ker_faceSum :
    chainRelations E ≤ LinearMap.ker (linearCombination K faceSum) := by
  refine Submodule.span_le.2 ?_
  rintro _ ((⟨n, e, x, y, h, rfl⟩ | ⟨n, e, i, x, rfl⟩) | ⟨n, e, X, s, t, r, rfl⟩)
  · simp [faceSum_eq_of_isIso h]
  · simp [faceSum_comap_predAbove i x]
  · simp [faceSum_smul_add]

variable (E) in
/-- The boundary map: the boundary of a simplex is the signed sum of its faces. -/
def boundary : SurfaceChains E →ₗ[K] SurfaceChains E := lift faceSum chainRelations_le_ker_faceSum

theorem boundary_surfaceChain (x : TwistedSimplex E n e) :
    boundary E (surfaceChain x) = faceSum ⟨n, e, x⟩ := lift_surfaceChain _ x

theorem boundary_boundary (x : SurfaceChains E) : boundary E (boundary E x) = 0 := by
  refine LinearMap.congr_fun (f := boundary E ∘ₗ boundary E) (g := 0)
    (hom_ext fun {n e} x => ?_) x
  rw [LinearMap.comp_apply, LinearMap.zero_apply, boundary_surfaceChain]
  obtain _ | _ | n := n
  · exact map_zero _
  · rw [faceSum, map_sum]
    exact Finset.sum_eq_zero fun i _ => by
      rw [map_smul, boundary_surfaceChain]
      exact smul_zero _
  · rw [faceSum, map_sum]
    refine Eq.trans ?_ (sum_faces_faces (K := K) fun θ => surfaceChain (x.comap θ))
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, boundary_surfaceChain, faceSum]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => congrArg _ (surfaceChain_comap_comap _ _ x))

end Boundary

section Degrees

variable (E) in
/-- The chains of degree `m`: a simplex of dimension `n` with a section of degree `e` has degree
`n + e`. -/
def ofDegree (m : ℤ) : Submodule K (SurfaceChains E) :=
  .span K {v | ∃ (n : ℕ) (e : ℤ) (x : TwistedSimplex E n e), n + e = m ∧ v = surfaceChain x}

theorem surfaceChain_mem (x : TwistedSimplex E n e) : surfaceChain x ∈ ofDegree E (n + e) :=
  Submodule.subset_span ⟨n, e, x, rfl, rfl⟩

/-- A linear map sends the chains of one degree into a submodule if it does so for simplices. -/
theorem map_mem_of_mem_ofDegree {M : Type*} [AddCommGroup M] [Module K M]
    (f : SurfaceChains E →ₗ[K] M) (S : Submodule K M) {m : ℤ}
    (h : ∀ {n e} (x : TwistedSimplex E n e), n + e = m → f (surfaceChain x) ∈ S)
    {x : SurfaceChains E} (hx : x ∈ ofDegree E m) : f x ∈ S := by
  refine (Submodule.span_le (p := S.comap f)).2 ?_ hx
  rintro _ ⟨n, e, x, hm, rfl⟩
  exact h x hm

theorem boundary_mem {m : ℤ} {x : SurfaceChains E} (hx : x ∈ ofDegree E m) :
    boundary E x ∈ ofDegree E (m - 1) := by
  refine map_mem_of_mem_ofDegree _ _ (fun {n e} x hm => ?_) hx
  rw [boundary_surfaceChain]
  cases n with
  | zero => exact zero_mem _
  | succ n =>
    refine sum_mem fun i _ => Submodule.smul_mem _ _ ?_
    rw [← hm, show ((n + 1 : ℕ) + e - 1 : ℤ) = n + e by push_cast; ring]
    exact surfaceChain_mem _

/-- The simplices in their degrees. -/
def homogeneousPart (x : Σ n e, TwistedSimplex E n e) : ⨁ m : ℤ, ofDegree E m :=
  DirectSum.lof K ℤ (fun m => ofDegree E m) (x.1 + x.2.1) ⟨_, surfaceChain_mem x.2.2⟩

theorem chainRelations_le_ker_homogeneousPart :
    chainRelations E ≤ LinearMap.ker (linearCombination K homogeneousPart) := by
  refine Submodule.span_le.2 ?_
  rintro _ ((⟨n, e, x, y, h, rfl⟩ | ⟨n, e, i, x, rfl⟩) | ⟨n, e, X, s, t, r, rfl⟩)
  · simp [homogeneousPart, surfaceChain_eq_of_isIso h]
  · simp only [SetLike.mem_coe, LinearMap.mem_ker, linearCombination_single, one_smul,
      homogeneousPart, surfaceChain_degenerate i x]
    exact map_zero _
  · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_add, map_smul,
      linearCombination_single, one_smul, homogeneousPart, surfaceChain_smul_add, sub_eq_zero]
    rw [← map_smul, ← map_add]
    rfl

/-- Every chain is uniquely a sum of homogeneous chains. -/
instance : DirectSum.Decomposition (ofDegree E) :=
  DirectSum.Decomposition.ofLinearMap _ (lift homogeneousPart chainRelations_le_ker_homogeneousPart)
    (hom_ext fun x => by
      rw [LinearMap.comp_apply, lift_surfaceChain]
      exact DirectSum.coeLinearMap_lof _ _ _)
    (DirectSum.linearMap_ext K fun m => LinearMap.ext fun ⟨x, hx⟩ => by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, DirectSum.coeLinearMap_lof]
      induction hx using Submodule.span_induction with
      | mem x h =>
        obtain ⟨n, e, x, rfl, rfl⟩ := h
        exact lift_surfaceChain _ x
      | zero => exact (map_zero _).trans (map_zero _).symm
      | add x y hx hy h h' =>
        rw [map_add, h, h', ← map_add]
        rfl
      | smul c x hx h =>
        rw [map_smul, h, ← map_smul]
        rfl)

end Degrees

end SurfaceChains

/-- The complexes `C_*(M(α, β), E)` of chains on the moduli space of surfaces from `α` to `β` with
coefficients in the graded local systems `E` on it.  A chain is a sum of simplices of surfaces with
sections of `E`, up to isomorphism.  The source's cellular chains have the same homology
(Prop. 8.0.4, `char K = 0`); for open surfaces and the powers of the determinant lines,
`exists_isCellularComparison` compares the two.

These are the complexes of morphisms of the source's differential graded categories.  Their
composition, by gluing surfaces, is given in `ModuliChains.category` for open surfaces and in
`OpenClosedChains.category` for open–closed ones, both for the powers of the determinant lines.

See more: costello-tcft-calabi-yau p.20
See more: costello-tcft-calabi-yau p.18
See more: costello-tcft-calabi-yau p.47
Convention: only the complexes `C_*(M(l₁, l₂), E)` (p. 18), in the singular form of p. 20, quasi-isomorphic to cellular chains; simplex first; extended simplices, degenerate ones zero; thin discs and annuli have length `≥ 0` (source: `0`, homotopy equivalent); without ends they have coarse moduli. In full: only the complexes of morphisms `C_*(M(l₁, l₂), E)` (p. 18) in the singular form of p. 20: simplices of surfaces with sections, simplex first, up to isomorphism, quasi-isomorphic to cellular chains (Prop. 8.0.4, char K = 0). Discs and annuli without ends have coarse moduli; simplices are extended, degenerate ones zero. Composition and identities are given in `ModuliChains.category` and `OpenClosedChains.category`. -/
def moduliComplex (K : Type u) [Field K] [CharZero K] {L : Type u} (α β : OpenClosedBoundary L) :
    ComplexFamily.{u, u} K (LocalSystem K α β) where
  obj E := .of K (SurfaceChains E)
  deg E := SurfaceChains.ofDegree E
  decomposition _ := inferInstance
  d E := SurfaceChains.boundary E
  d_mem := SurfaceChains.boundary_mem
  d_d := SurfaceChains.boundary_boundary

end StatementNotions.OpenModuli

end
