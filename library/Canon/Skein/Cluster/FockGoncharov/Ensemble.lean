import Canon.Skein.Cluster.Ensemble.Duality
import Canon.Skein.Cluster.Ensemble.ModularGroup
import Canon.Skein.Cluster.FockGoncharov.ModularGroup
import Canon.Skein.Cluster.FockGoncharov.PositiveSpace
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.RingTheory.Kaehler.Basic


noncomputable section

open CategoryTheory
universe u

namespace ClusterAlgebra.Feed
variable {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]

def symmetry (σ : Equiv.Perm I) (i : Feed I) (x : I → K) : Feed I × (I → K) :=
  (i.relabel σ.symm, x ∘ σ)

def ClusterStep.xPullback : {i j : Feed I} → ClusterStep i j → (I → K) → I → K
  | _, _, .mutate i k => i.mutateXCluster k
  | _, _, .relabel _ σ => fun x => x ∘ σ.symm

def ClusterTransformation.xPullback {i : Feed I} :
    {j : Feed I} → i.ClusterTransformation j → (I → K) → I → K
  | _, .nil => id
  | _, .cons c e => ClusterStep.xPullback (I := I) e ∘ xPullback c

def ClusterStep.tropicalXPullback {R : Type*} [Ring R] [LinearOrder R] :
    {i j : Feed I} → ClusterStep i j → (I → R) → I → R
  | _, _, .mutate i k => fun x a => if a = k then -x k else
      x a - i.ε a k * max 0 (-(i.ε a k).sign * x k)
  | _, _, .relabel _ σ => fun x => x ∘ σ.symm

def ClusterTransformation.tropicalXPullback {R : Type*} [Ring R] [LinearOrder R] {i : Feed I} :
    {j : Feed I} → i.ClusterTransformation j → (I → R) → I → R
  | _, .nil => id
  | _, .cons c e => ClusterStep.tropicalXPullback (I := I) e ∘ tropicalXPullback c

def twoFormCoeff (i : Feed I) (a b : I) : ℤ := i.d a * i.ε a b

def cartanTropicalA (i : Feed I) : AddSubgroup (I → ℤ) := i.ε.mulVecLin.ker.toAddSubgroup

def cartanProjectionX {M : Type*} [CommGroup M] (i : Feed I) (x : I → M) :
    i.ensembleMap.ker →+ Additive M where
  toFun α := .ofMul (∏ a, x a ^ (α : I → ℤ) a)
  map_zero' := by
    simp only [ZeroMemClass.coe_zero, Pi.zero_apply, zpow_ofNat, pow_zero, Finset.prod_const_one,
      ofMul_one]
  map_add' α β := by
    simp only [AddSubgroup.coe_add, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, ofMul_mul,
      ofMul_prod, ofMul_zpow]

def cartanProjectionXScheme (i : Feed I) :
    AlgebraicGeometry.torusOfLattice (I → ℤ) ⟶
      i.ensembleTorusX :=
  AlgebraicGeometry.torusOfLattice.map i.ensembleMap.ker.subtype

def tropicalPoissonBracket (i : Feed I) : (I → ℝ) →ₗ[ℝ] (I → ℝ) →ₗ[ℝ] ℝ :=
  Matrix.toLinearMap₂' ℝ (Matrix.of fun a b => (i.ε a b : ℝ) / i.d b)

def ClusterStep.langlandsDualAPullback : {i j : Feed I} → ClusterStep i j → (I → K) → I → K
  | _, _, .mutate i k => i.integralLanglandsDual.mutateACluster k
  | _, _, .relabel _ σ => fun y => y ∘ σ.symm

def ClusterTransformation.langlandsDualAChart {i : Feed I} :
    {j : Feed I} → i.ClusterTransformation j → I → FractionRing (MvPolynomial I ℤ)
  | _, .nil => fun a => algebraMap (MvPolynomial I ℤ) _ (MvPolynomial.X a)
  | _, .cons c e => ClusterStep.langlandsDualAPullback (I := I) e (langlandsDualAChart c)

def canonicalMapX (i : Feed I) {j : Feed I} (c : i.ClusterTransformation j)
    (l : {l : I → ℤ // ∀ a, 0 ≤ c.tropicalXPullback l a}) : FractionRing (MvPolynomial I ℤ) :=
  ∏ a, c.langlandsDualAChart a ^ (c.tropicalXPullback l.1 a).toNat

end ClusterAlgebra.Feed

namespace ClusterEnsemble.LatticeSeed
variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]

/-- The exchange data of a seed with no frozen index: its exchange matrix and multipliers. -/
def unfrozenFeed (s : LatticeSeed I Λ) (h : s.frozen = ∅) : ClusterAlgebra.Feed I where
  ε := Matrix.of fun a b => ⌊s.toSeed.ε a b⌋
  d := s.d
  d_pos := s.d_pos
  skew a b := by
    have hint : ∀ a b, (⌊s.toSeed.ε a b⌋ : ℚ) = s.toSeed.ε a b := fun a b => by
      obtain ⟨n, hn⟩ := s.toSeed.ε_int a b
        (by simp only [toSeed, h, Set.mem_empty_iff_false, and_self, not_false_eq_true])
      rw [hn, Int.floor_intCast]
    have e : ((⌊s.toSeed.ε a b⌋ * s.d a : ℤ) : ℚ) = ((-(⌊s.toSeed.ε b a⌋ * s.d b) : ℤ) : ℚ) := by
      push_cast
      rw [hint, hint]
      simp only [toSeed, Matrix.of_apply]
      rw [s.form_skew (s.basis a)]
      ring
    exact_mod_cast e

def freeze (s : LatticeSeed I Λ) (J : Set I) : LatticeSeed I Λ where
  __ := s
  frozen := s.frozen ∪ J
  integral a b h := s.integral a b (fun h' => h ⟨Or.inl h'.1, Or.inl h'.2⟩)

def ClusterStep.tropicalXMap {s : LatticeSeed I Λ} :
    {t : LatticeSeed I Λ} → s.ClusterStep t → (I → ℤ) → I → ℤ
  | _, .mutate k _ => fun x a => if a = k then -x k else
      x a - ⌊s.toSeed.ε a k⌋ * max 0 (-(⌊s.toSeed.ε a k⌋).sign * x k)
  | _, .iso e => fun x => x ∘ e.σ.symm

def ClusterTransformation.tropicalXMap {s : LatticeSeed I Λ} : {t : LatticeSeed I Λ} →
    s.ClusterTransformation t → (I → ℤ) → I → ℤ
  | _, .nil => id
  | _, .cons c e => ClusterStep.tropicalXMap (s := _) e ∘ tropicalXMap c

def IsNonnegativeSeed {s₀ s : LatticeSeed I Λ} (c : s₀.ClusterTransformation s) (l : I → ℤ) :
    Prop :=
  ∀ a, 0 ≤ c.tropicalXMap l a

def zeroSubseed {s₀ s : LatticeSeed I Λ} (c : s₀.ClusterTransformation s) (l : I → ℤ) : Set I :=
  {a | c.tropicalXMap l a = 0}

/-- Equivalence of seeds with subseeds. The seeds `s` and `t` are reached from `s₀` by the cluster
transformations `c` and `c'`, which give every tropical point its coordinates at `s` and at `t`;
their subseeds have the vertices `J` and `J'`. The two are equivalent if successive mutations at
vertices of `J` lead from `s` to a seed `u`, and an isomorphism `u ≅ t` carries `J` to `J'` and the
coordinates of every tropical point at `u` to its coordinates at `t`.

See more: fock-goncharov-cluster-ensembles p.48
Convention: the source names the mutations only. To have one class for each cone, as it claims on the next page, two seeds must count as one if an isomorphism between them respects the coordinates of all tropical points, and so they do here. -/
def SubseedEquivalent {s₀ s t : LatticeSeed I Λ} (c : s₀.ClusterTransformation s) (J : Set I)
    (c' : s₀.ClusterTransformation t) (J' : Set I) : Prop :=
  ∃ (u : LatticeSeed I Λ) (m : s.ClusterTransformation u) (e : u.Iso t),
    (∀ x ∈ m.word, x ∈ Sum.inl '' J) ∧ e.σ '' J = J' ∧
      c'.tropicalXMap = ClusterTransformation.tropicalXMap ((c.comp m).cons (.iso e))

def ClusterTransformation.IsXTrivial {s : LatticeSeed I Λ} (c : s.ClusterTransformation s) : Prop :=
  ∀ (K : Type) [CommRing K] (x y), (c.toriMap K).1 x = some y → y = x

inductive XTrivialHomRel : HomRel (Quiver.FreeGroupoid (LatticeSeed I Λ))
  | of {s : LatticeSeed I Λ} (c : s.ClusterTransformation s) (h : c.IsXTrivial) :
      XTrivialHomRel (composePath ((Quiver.FreeGroupoid.of _).mapPath c)) (𝟙 _)

abbrev ClusterMappingClassGroup (s : LatticeSeed I Λ) : Type :=
  Aut (⟨⟨s⟩⟩ : CategoryTheory.Quotient (XTrivialHomRel (I := I) (Λ := Λ)))

def cartanCharactersX (s : LatticeSeed I Λ) : AddSubgroup Λ := s.leftKernel.toAddSubgroup

def cartanProjectionXOfSeed (s : LatticeSeed I Λ) :
    AlgebraicGeometry.torusOfLattice Λ ⟶
      AlgebraicGeometry.torusOfLattice
        s.cartanCharactersX :=
  AlgebraicGeometry.torusOfLattice.map
    s.cartanCharactersX.subtype

def ClusterStep.tropicalAMap {R : Type*} [Ring R] [LinearOrder R] {s : LatticeSeed I Λ} :
    {t : LatticeSeed I Λ} → s.ClusterStep t → (I → R) → I → R
  | _, .mutate k _ => fun a => Function.update a k (-a k +
      max (∑ b, ((⌊s.toSeed.ε k b⌋).toNat : R) * a b) (∑ b, ((-⌊s.toSeed.ε k b⌋).toNat : R) * a b))
  | _, .iso e => fun a => a ∘ e.σ.symm

def ClusterTransformation.tropicalAMap {R : Type*} [Ring R] [LinearOrder R]
    {s : LatticeSeed I Λ} : {t : LatticeSeed I Λ} → s.ClusterTransformation t → (I → R) → I → R
  | _, .nil => id
  | _, .cons c e => ClusterStep.tropicalAMap (s := _) e ∘ tropicalAMap c

def ClusterStep.tropicalXMapOver {R : Type*} [Ring R] [LinearOrder R] {s : LatticeSeed I Λ} :
    {t : LatticeSeed I Λ} → s.ClusterStep t → (I → R) → I → R
  | _, .mutate k _ => fun x a => if a = k then -x k else
      x a - (⌊s.toSeed.ε a k⌋ : R) * max 0 (-((⌊s.toSeed.ε a k⌋).sign : R) * x k)
  | _, .iso e => fun x => x ∘ e.σ.symm

def ClusterTransformation.tropicalXMapOver {R : Type*} [Ring R] [LinearOrder R]
    {s : LatticeSeed I Λ} : {t : LatticeSeed I Λ} → s.ClusterTransformation t → (I → R) → I → R
  | _, .nil => id
  | _, .cons c e => ClusterStep.tropicalXMapOver (s := _) e ∘ tropicalXMapOver c

def finiteTypePairingOfSeed (s : LatticeSeed I Λ) (a x : I → ℝ) : ℝ :=
  sSup {r | ∃ (t : LatticeSeed I Λ) (c : s.ClusterTransformation t),
    r = ∑ k, (t.d k : ℝ) * c.tropicalAMap a k * c.tropicalXMapOver x k}

end ClusterEnsemble.LatticeSeed
