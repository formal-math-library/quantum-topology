/-
The chain complex of signed tuples with coefficients in a functor.
-/
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Chain complexes of signed tuples with coefficients

Let `V S` be modules indexed by the finite sets `S` of elements of `β`, with maps `V S → V T` for
`T ⊆ S`.  The chains of degree `m` are the sums of elements of `V {B₁, …, Bₘ}` over the tuples of
distinct elements of `β`, two orders of a tuple differing by the sign of the permutation, and the
boundary is the alternating sum of forgetting an entry.
-/

open Function DirectSum CategoryTheory Opposite

universe u v w

noncomputable section

namespace PLBlob.SignedTuples

variable {k : Type w} [CommRing k] {β : Type v} (V : (Finset β)ᵒᵖ ⥤ ModuleCat.{u} k)

/-- The map to the module of a smaller set. -/
abbrev res {S T : Finset β} (h : T ⊆ S) : V.obj (op S) →ₗ[k] V.obj (op T) :=
  (V.map (homOfLE h).op).hom

/-- The map to the same set is the identity. -/
theorem res_refl (S : Finset β) (x : V.obj (op S)) : res V (Finset.Subset.refl S) x = x := by
  change (V.map (𝟙 (op S))).hom x = x
  rw [V.map_id]
  rfl

/-- The maps to smaller sets compose. -/
theorem res_res {S T R : Finset β} (h : T ⊆ S) (h' : R ⊆ T) (x : V.obj (op S)) :
    res V h' (res V h x) = res V (h'.trans h) x := by
  change (V.map (homOfLE h').op).hom ((V.map (homOfLE h).op).hom x) = _
  rw [← ModuleCat.comp_apply, ← V.map_comp]
  rfl

/-- The set of the entries of a tuple. -/
abbrev entries {m : ℕ} (B : Fin m ↪ β) : Finset β := Finset.univ.map B

/-- The tuple in another order. -/
abbrev reorder {m : ℕ} (B : Fin m ↪ β) (σ : Equiv.Perm (Fin m)) : Fin m ↪ β :=
  σ.toEmbedding.trans B

/-- The tuple without one entry. -/
abbrev forget {m : ℕ} (B : Fin (m + 1) ↪ β) (i : Fin (m + 1)) : Fin m ↪ β :=
  i.succAboveEmb.trans B

/-- The entries of a part of a tuple are entries of the tuple. -/
theorem entries_subset {l m : ℕ} (f : Fin l ↪ Fin m) (B : Fin m ↪ β) :
    entries (f.trans B) ⊆ entries B := fun b hb => by
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hb
  exact Finset.mem_map_of_mem B (Finset.mem_univ (f i))

/-- The sum over the tuples of distinct elements. -/
abbrev Diagrams (m : ℕ) : Type (max u v) := ⨁ B : Fin m ↪ β, V.obj (op (entries B))

open Classical in
/-- The tuple `B` with label `x`. -/
abbrev single {m : ℕ} (B : Fin m ↪ β) : V.obj (op (entries B)) →ₗ[k] Diagrams V m :=
  DirectSum.lof k _ (fun B : Fin m ↪ β => V.obj (op (entries B))) B

/-- The relations identifying two orders up to the sign. -/
def orderRelations (m : ℕ) : Submodule k (Diagrams V m) :=
  Submodule.span k (Set.range fun p : Σ B : Fin m ↪ β,
      Equiv.Perm (Fin m) × V.obj (op (entries B)) =>
    single V (reorder p.1 p.2.1) (res V (entries_subset _ p.1) p.2.2) -
      (Equiv.Perm.sign p.2.1 : ℤ) • single V p.1 p.2.2)

/-- The chains of degree `m`. -/
abbrev Chains (m : ℕ) : Type (max u v) := Diagrams V m ⧸ orderRelations V m

/-- The class of the tuple `B` with the label that an element over a larger set gives. -/
def gen {m : ℕ} (B : Fin m ↪ β) {S : Finset β} (h : entries B ⊆ S) :
    V.obj (op S) →ₗ[k] Chains V m :=
  (orderRelations V m).mkQ ∘ₗ single V B ∘ₗ res V h

/-- Equal tuples have equal classes. -/
theorem gen_congr {m : ℕ} {B B' : Fin m ↪ β} (e : B = B') {S : Finset β} (h : entries B ⊆ S)
    (h' : entries B' ⊆ S) (x : V.obj (op S)) : gen V B h x = gen V B' h' x := by
  subst e
  rfl

/-- The class depends only on the label over the set of the entries. -/
theorem gen_res {m : ℕ} (B : Fin m ↪ β) {S T : Finset β} (h : entries B ⊆ T) (h' : T ⊆ S)
    (x : V.obj (op S)) : gen V B h (res V h' x) = gen V B (h.trans h') x := by
  simp only [gen, LinearMap.comp_apply, res_res]

/-- Reordering multiplies by the sign. -/
theorem gen_reorder {m : ℕ} (B : Fin m ↪ β) (σ : Equiv.Perm (Fin m)) {S : Finset β}
    (h : entries B ⊆ S) (x : V.obj (op S)) :
    gen V (reorder B σ) ((entries_subset _ B).trans h) x =
      (Equiv.Perm.sign σ : ℤ) • gen V B h x := by
  rw [← gen_res V (reorder B σ) (entries_subset _ B) h x]
  simp only [gen, LinearMap.comp_apply, ← map_zsmul]
  refine (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨⟨B, σ, res V h x⟩, ?_⟩)
  simp only [map_zsmul]

variable {V} in
/-- Linear maps agree if they agree on the classes of tuples. -/
theorem hom_ext {m : ℕ} {A : Type*} [AddCommGroup A] [Module k A] {f g : Chains V m →ₗ[k] A}
    (h : ∀ (B : Fin m ↪ β) (x : V.obj (op (entries B))),
      f (gen V B (Finset.Subset.refl _) x) = g (gen V B (Finset.Subset.refl _) x)) : f = g := by
  classical
  refine Submodule.linearMap_qext _ (DirectSum.linearMap_ext k fun B => LinearMap.ext fun x => ?_)
  simpa only [gen, LinearMap.comp_apply, res_refl] using h B x

variable {V} in
/-- A map that is alternating in the tuple gives a map of the chains. -/
def lift {m : ℕ} {A : Type*} [AddCommGroup A] [Module k A]
    (f : ∀ B : Fin m ↪ β, V.obj (op (entries B)) →ₗ[k] A)
    (hf : ∀ B (σ : Equiv.Perm (Fin m)) x,
      f (reorder B σ) (res V (entries_subset _ B) x) = (Equiv.Perm.sign σ : ℤ) • f B x) :
    Chains V m →ₗ[k] A := by
  classical
  exact (orderRelations V m).liftQ (DirectSum.toModule k _ _ f) <| Submodule.span_le.2 <| by
    rintro _ ⟨⟨B, σ, x⟩, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_zsmul, single, single,
      DirectSum.toModule_lof, DirectSum.toModule_lof, hf, sub_self]

variable {V} in
/-- The map on the class of a tuple. -/
theorem lift_gen {m : ℕ} {A : Type*} [AddCommGroup A] [Module k A]
    (f : ∀ B : Fin m ↪ β, V.obj (op (entries B)) →ₗ[k] A) (hf) (B : Fin m ↪ β) {S : Finset β}
    (h : entries B ⊆ S) (x : V.obj (op S)) : lift f hf (gen V B h x) = f B (res V h x) := by
  classical
  exact DirectSum.toModule_lof ..

/-- The boundary: the alternating sum of forgetting an entry. -/
def boundary (m : ℕ) : Chains V (m + 1) →ₗ[k] Chains V m :=
  lift (fun B => ∑ i : Fin (m + 1), (-1 : k) ^ (i : ℕ) • gen V (forget B i) (entries_subset _ B))
    fun B σ x => by
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, gen_res]
  refine Fintype.sum_equiv σ _ _ fun i => ?_
  -- the permutation induced between the complements of `i` and of `σ i`
  let ρ : Equiv.Perm (Fin (m + 1)) := i.cycleRange.symm.trans (σ.trans (σ i).cycleRange)
  obtain ⟨⟨p, τ⟩, hρ⟩ := Equiv.Perm.decomposeFin.symm.surjective ρ
  have hp : p = 0 := by
    have := Equiv.Perm.decomposeFin_symm_apply_zero p τ
    rw [hρ] at this
    simpa [ρ, Fin.cycleRange_symm_zero, Fin.cycleRange_self] using this.symm
  subst hp
  have hcomm : ∀ l, σ (i.succAbove l) = (σ i).succAbove (τ l) := fun l => by
    have h1 := Equiv.Perm.decomposeFin_symm_apply_succ τ 0 l
    rw [hρ, Equiv.swap_self, Equiv.refl_apply] at h1
    apply (σ i).cycleRange.injective
    rw [Fin.cycleRange_succAbove]
    simpa [ρ, Fin.cycleRange_symm_succ] using h1
  have hsign : Equiv.Perm.sign τ = (-1) ^ (i : ℕ) * ((-1) ^ (σ i : ℕ) * Equiv.Perm.sign σ) := by
    have h1 := Equiv.Perm.decomposeFin.symm_sign 0 τ
    rw [hρ, if_pos rfl, one_mul] at h1
    rw [← h1]
    simp [ρ, mul_comm]
  have hfun : forget (reorder B σ) i = reorder (forget B (σ i)) τ :=
    DFunLike.ext _ _ fun l => by simp [hcomm l]
  rw [gen_congr V hfun _ ((entries_subset _ _).trans (entries_subset _ _)),
    gen_reorder V (forget B (σ i)) τ (entries_subset _ _), hsign]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  simp only [← Int.cast_smul_eq_zsmul k, smul_smul, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one]
  congr 1
  rw [← mul_assoc, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul, mul_comm]

/-- The boundary of the class of a tuple. -/
theorem boundary_gen {m : ℕ} (B : Fin (m + 1) ↪ β) {S : Finset β} (h : entries B ⊆ S)
    (x : V.obj (op S)) :
    boundary V m (gen V B h x) = ∑ i : Fin (m + 1), (-1 : k) ^ (i : ℕ) •
      gen V (forget B i) ((entries_subset _ B).trans h) x := by
  simp only [boundary, lift_gen, LinearMap.sum_apply, LinearMap.smul_apply, gen_res]

/-- The boundary squares to zero. -/
theorem boundary_comp (m : ℕ) : boundary V m ∘ₗ boundary V (m + 1) = 0 := by
  refine hom_ext fun B x => ?_
  simp only [LinearMap.comp_apply, boundary_gen, map_sum, map_smul, Finset.smul_sum, smul_smul,
    ← Finset.sum_product']
  let S : Finset (Fin (m + 2) × Fin (m + 1)) := {p | (p.1 : ℕ) ≤ (p.2 : ℕ)}
  rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl S, LinearMap.zero_apply,
    ← eq_neg_iff_add_eq_zero, ← Finset.sum_neg_distrib]
  refine Finset.sum_bij'
    (fun p hp => (p.2.succ, ⟨p.1, by have := p.2.isLt; simp [S] at hp; omega⟩))
    (fun p hp => (p.2.castSucc, ⟨p.1 - 1, by have := p.1.isLt; simp [S] at hp; omega⟩))
    (fun p hp => by simp [S] at hp ⊢; omega) (fun p hp => by simp [S] at hp ⊢; omega)
    (fun p hp => by simp) (fun p hp => by simp [S] at hp; ext <;> simp; omega) fun p hp => ?_
  simp [S] at hp
  have hfun : forget (forget B p.1) p.2 =
      forget (forget B p.2.succ) ⟨p.1, by have := p.2.isLt; omega⟩ := by
    refine DFunLike.ext _ _ fun l => ?_
    simp only [Embedding.trans_apply, Fin.succAboveEmb_apply]
    refine congrArg B ?_
    have := l.isLt; have := p.1.isLt; have := p.2.isLt
    ext
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ, apply_ite Fin.val]
    grind
  rw [gen_congr V hfun _ (((entries_subset _ _).trans (entries_subset _ _)).trans
    (Finset.Subset.refl _)), ← neg_smul]
  congr 1
  simp only [Fin.val_succ, pow_succ]
  ring

/-- The label of a tuple without entries. -/
def toEmpty : Chains V 0 →ₗ[k] V.obj (op ∅) :=
  lift (fun _ => res V (Finset.empty_subset _)) fun B σ x => by
    rw [Subsingleton.elim σ 1]
    simp [res_res]

/-- The **chain complex of signed tuples**.  A tuple of distinct elements of `β` has coefficients in
the module that `V` gives to the set of its entries, and the maps of `V` forget an entry.  If `β` is
the set of blobs and `V` gives the diagrams on a set of blobs, then this is the blob complex. -/
def complex : ChainComplex (ModuleCat.{max u v} k) ℕ :=
  ChainComplex.of (fun m => ModuleCat.of k (Chains V m))
    (fun m => ModuleCat.ofHom (boundary V m)) fun m => ModuleCat.hom_ext (boundary_comp V m)

/-- The differential is the boundary. -/
theorem complex_d (m : ℕ) : (complex V).d (m + 1) m = ModuleCat.ofHom (boundary V m) :=
  ChainComplex.of_d (fun m => ModuleCat.of k (Chains V m))
    (fun m => ModuleCat.ofHom (boundary V m)) m

end PLBlob.SignedTuples
