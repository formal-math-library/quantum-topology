import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Singular
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy
import Mathlib.Algebra.Homology.ConcreteCategory


open CategoryTheory Geometry
open Geometry.SimplicialComplex AlgebraicTopology
open Set Topology

noncomputable section

-- The functor `H₁(-; ℝ)` on spaces, written with unbundled spaces and maps.

abbrev realH1 (S : Type) [TopologicalSpace S] :
    ModuleCat.{0} ℝ :=
  ((singularHomologyFunctor (ModuleCat.{0} ℝ) 1).obj
    (ModuleCat.of ℝ ℝ)).obj (TopCat.of S)

def realH1Map {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
    (φ : C(S, T)) : realH1 S →ₗ[ℝ] realH1 T :=
  (((singularHomologyFunctor (ModuleCat.{0} ℝ) 1).obj
    (ModuleCat.of ℝ ℝ)).map (TopCat.ofHom φ)).hom

section NotationPlumbing

@[simp]
lemma realH1Map_id (S : Type) [TopologicalSpace S] :
    realH1Map (ContinuousMap.id S) = LinearMap.id := by
  have onId := ((singularHomologyFunctor (ModuleCat.{0} ℝ) 1).obj
    (ModuleCat.of ℝ ℝ)).map_id (TopCat.of S)
  exact congrArg ModuleCat.Hom.hom onId

@[simp]
lemma realH1Map_comp {S T U : Type}
    [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace U]
    (ψ : C(T, U)) (φ : C(S, T)) :
    realH1Map (ψ.comp φ) = realH1Map ψ ∘ₗ realH1Map φ := by
  have onComp := ((singularHomologyFunctor (ModuleCat.{0} ℝ) 1).obj
    (ModuleCat.of ℝ ℝ)).map_comp (TopCat.ofHom φ) (TopCat.ofHom ψ)
  exact congrArg ModuleCat.Hom.hom onComp

abbrev realH1MapHomeomorph {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
    (h : S ≃ₜ T) : realH1 S →ₗ[ℝ] realH1 T :=
  realH1Map ⟨h, h.continuous⟩

@[simp]
lemma realH1MapHomeomorph_refl (S : Type) [TopologicalSpace S] :
    realH1MapHomeomorph (Homeomorph.refl S) = LinearMap.id :=
  realH1Map_id S

@[simp]
lemma realH1MapHomeomorph_trans {S T U : Type}
    [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace U]
    (h : S ≃ₜ T) (k : T ≃ₜ U) :
    realH1MapHomeomorph (h.trans k) = realH1MapHomeomorph k ∘ₗ realH1MapHomeomorph h :=
  realH1Map_comp (⟨k, k.continuous⟩ : C(T, U)) (⟨h, h.continuous⟩ : C(S, T))

end NotationPlumbing

namespace PLIntersection

-- Paths as one-chains: their boundary, and the homology class of a closed combination.
section Chains

open AlgebraicTopology Simplicial

variable (A : Type) [Ring A]
variable (S : Type) [TopologicalSpace S]

abbrev Pth : Type :=
  Σ a b : S, Path a b

def bd : (Pth S →₀ A) →ₗ[A] (S →₀ A) :=
  Finsupp.linearCombination A fun p : Pth S =>
    Finsupp.single p.2.1 (1 : A) - Finsupp.single p.1 (1 : A)

def Zc : Submodule A (Pth S →₀ A) :=
  LinearMap.ker (bd A S)

abbrev singularSet : SSet.{0} :=
  TopCat.toSSet.obj (TopCat.of S)

abbrev singularComplex :
    ChainComplex (ModuleCat.{0} A) ℕ :=
  (singularSet S).chainComplex (ModuleCat.of A A)

variable {S}

def gen {m : ℕ} (t : singularSet S _⦋m⦌) :
    (singularComplex A S).X m :=
  ((singularSet S).ιChainComplex (R := ModuleCat.of A A) t).hom (1 : A)

def pI {a b : S} (p : Path a b) :
    TopCat.I ⟶ TopCat.of S :=
  TopCat.ofHom ⟨fun r => p r.down, by fun_prop⟩

def sim1 (p : Pth S) : singularSet S _⦋1⦌ :=
  TopCat.toSSetObj₁Equiv.symm (pI p.2.2)

def sim0 (a : S) : singularSet S _⦋0⦌ :=
  TopCat.toSSetObj₀Equiv.symm a

lemma pI_zero {a b : S} (p : Path a b) : pI p 0 = a :=
  p.source

lemma pI_one {a b : S} (p : Path a b) : pI p 1 = b :=
  p.target

variable (S)

def c1 : (Pth S →₀ A) →ₗ[A] (singularComplex A S).X 1 :=
  Finsupp.linearCombination A fun p => gen A (sim1 p)

def c0 : (S →₀ A) →ₗ[A] (singularComplex A S).X 0 :=
  Finsupp.linearCombination A fun a => gen A (sim0 a)

variable {A S}

lemma d_gen (t : singularSet S _⦋1⦌) :
    ((singularComplex A S).d 1 0).hom (gen A t) =
      gen A ((singularSet S).δ 0 t) - gen A ((singularSet S).δ 1 t) := by
  -- An edge has two faces, and they enter with opposite signs.
  have twoFaces :
      (singularSet S).ιChainComplex (R := ModuleCat.of A A) t ≫ (singularComplex A S).d 1 0 =
        (singularSet S).ιChainComplex ((singularSet S).δ 0 t) -
          (singularSet S).ιChainComplex ((singularSet S).δ 1 t) := by
    rw [SSet.ιChainComplex_d]
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul,
      sub_eq_add_neg]
  exact congrArg (fun g => g.hom (1 : A)) twoFaces

lemma d_sim1 (p : Pth S) :
    ((singularComplex A S).d 1 0).hom (gen A (sim1 p)) =
      gen A (sim0 p.2.1) - gen A (sim0 p.1) := by
  rw [d_gen, sim1, TopCat.δ_zero_toSSetObj₁Equiv.symm,
    TopCat.δ_one_toSSetObj₁Equiv.symm, pI_zero, pI_one]
  rfl

lemma d_c1 (w : Pth S →₀ A) :
    ((singularComplex A S).d 1 0).hom (c1 A S w) = c0 A S (bd A S w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add p q ihp ihq =>
    iterate 4 rw [map_add]
    rw [ihp, ihq]
  | single p r =>
    rw [c1, Finsupp.linearCombination_single, map_smul, d_sim1, bd,
      Finsupp.linearCombination_single, map_smul, map_sub, c0,
      Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      one_smul, one_smul]

lemma d_c1_zc (w : Zc A S) :
    ((singularComplex A S).d 1 0).hom (c1 A S w.1) = 0 := by
  have closed : bd A S w.1 = 0 := LinearMap.mem_ker.mp w.2
  exact (d_c1 w.1).trans (by rw [closed, map_zero])

variable (A S)

def kap (w : Zc A S) :
    ((singularHomologyFunctor (ModuleCat.{0} A) 1).obj
      (ModuleCat.of A A)).obj (TopCat.of S) :=
  ((singularComplex A S).homologyπ 1).hom
    ((singularComplex A S).cyclesMk (c1 A S w.1) 0
      (ChainComplex.next_nat_succ 0) (d_c1_zc w))

end Chains

-- The signed count of crossings between edge cycles and dual cycles of a triangulated surface.
section Law

variable {S : Type} [TopologicalSpace S]
variable (K : PLManifold 2 S)

def segPth (F : Finset (EuclideanSpace ℝ (Fin K.N)))
    (hF : F ∈ K.complex.faces) (a b : EuclideanSpace ℝ (Fin K.N))
    (ha : a ∈ convexHull ℝ (F : Set _)) (hb : b ∈ convexHull ℝ (F : Set _)) :
    Pth S :=
  have inside : ∀ r : ℝ, r ∈ Set.Icc (0 : ℝ) 1 → AffineMap.lineMap a b r ∈ K.complex.space :=
    fun r hr => K.complex.convexHull_subset_space hF
      ((convex_convexHull ℝ _).lineMap_mem ha hb hr)
  ⟨_, _,
    { toFun := fun r => K.homeo ⟨AffineMap.lineMap a b (r : ℝ), inside r r.2⟩
      continuous_toFun :=
        K.homeo.continuous.comp
          (Continuous.subtype_mk
            (AffineMap.lineMap_continuous.comp continuous_subtype_val) _)
      source' := by
        simp only [Set.Icc.coe_zero, AffineMap.lineMap_apply_zero]
        rfl
      target' := by
        simp only [Set.Icc.coe_one, AffineMap.lineMap_apply_one]
        rfl }⟩

def Edge : Type :=
  {q : EuclideanSpace ℝ (Fin K.N) × EuclideanSpace ℝ (Fin K.N) //
    ∃ F ∈ K.complex.faces, F.card = 2 ∧ q.1 ∈ F ∧ q.2 ∈ F ∧ q.1 ≠ q.2}

def DualEdge : Type :=
  {q : Finset (EuclideanSpace ℝ (Fin K.N)) × Finset _ //
    q.1 ∈ K.complex.faces ∧ q.2 ∈ K.complex.faces ∧
      q.1.card = 3 ∧ q.2.card = 3 ∧ (q.1 ∩ q.2).card = 2}

def bary (F : Finset (EuclideanSpace ℝ (Fin K.N))) :
    EuclideanSpace ℝ (Fin K.N) :=
  F.centerMass (fun _ => (1 : ℝ)) id

lemma bary_mem {F G : Finset (EuclideanSpace ℝ (Fin K.N))}
    (hFG : F ⊆ G) (hF : F.Nonempty) :
    bary K F ∈ convexHull ℝ (G : Set _) := by
  have total : 0 < ∑ _i ∈ F, (1 : ℝ) :=
    Finset.sum_pos (fun _ _ => zero_lt_one) hF
  have incl : (F : Set (EuclideanSpace ℝ (Fin K.N))) ⊆ (G : Set _) :=
    Finset.coe_subset.mpr hFG
  exact convexHull_mono incl
    (F.centerMass_id_mem_convexHull (fun _ _ => zero_le_one) total)

def edgePth (ed : Edge K) : Pth S :=
  segPth K _ ed.2.choose_spec.1 _ _
    (subset_convexHull ℝ _ ed.2.choose_spec.2.2.1)
    (subset_convexHull ℝ _ ed.2.choose_spec.2.2.2.1)

def dualChain (g : DualEdge K) : Pth S →₀ ℝ :=
  have common : (g.1.1 ∩ g.1.2).Nonempty :=
    Finset.card_pos.1 (by rw [g.2.2.2.2.2]; norm_num)
  have left : g.1.1.Nonempty :=
    Finset.card_pos.1 (by rw [g.2.2.2.1]; norm_num)
  have right : g.1.2.Nonempty :=
    Finset.card_pos.1 (by rw [g.2.2.2.2.1]; norm_num)
  Finsupp.single
      (segPth K _ g.2.1 _ _ (bary_mem K subset_rfl left)
        (bary_mem K Finset.inter_subset_left common)) 1 +
    Finsupp.single
      (segPth K _ g.2.2.1 _ _ (bary_mem K Finset.inter_subset_right common)
        (bary_mem K subset_rfl right)) 1

def edgeSing (u : Edge K →₀ ℝ) : Pth S →₀ ℝ :=
  Finsupp.mapDomain (edgePth K) u

def dualSing (v : DualEdge K →₀ ℝ) : Pth S →₀ ℝ :=
  v.sum fun g r => r • dualChain K g

variable (ori : K.complex.Orientation 2)

open scoped Classical in
def crossSign (ed : Edge K) (g : DualEdge K) : ℝ :=
  if g.1.1 ∩ g.1.2 = {ed.1.1, ed.1.2} then
    ∑ p ∈ g.1.2 \ {ed.1.1, ed.1.2}, (ori.toFun ![ed.1.1, ed.1.2, p] : ℝ)
  else 0

def crossing (u : Edge K →₀ ℝ) (v : DualEdge K →₀ ℝ) : ℝ :=
  u.sum fun ed r => v.sum fun g t => r * t * crossSign K ori ed g

def IsPLIntersectionForm
    (B : LinearMap.BilinForm ℝ (realH1 S)) : Prop :=
  ∀ (u : Edge K →₀ ℝ) (hu : edgeSing K u ∈ Zc ℝ S)
    (v : DualEdge K →₀ ℝ) (hv : dualSing K v ∈ Zc ℝ S),
    B (kap ℝ S ⟨_, hu⟩) (kap ℝ S ⟨_, hv⟩) = crossing K ori u v

end Law

end PLIntersection
