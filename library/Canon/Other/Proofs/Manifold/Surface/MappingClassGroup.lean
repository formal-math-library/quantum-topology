import Canon.Other.Proofs.Manifold.Orientation
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Mapping class groups

The mapping class group of an oriented manifold `M` with a set `P` of marked points is the group
of orientation preserving diffeomorphisms of `M` that carry `P` onto itself, modulo those that
are smoothly isotopic to the identity by an isotopy that fixes the marked points. It is meant for
compact surfaces with finitely many marked points, in the interior or on the boundary; this is the
group of surfaces with chosen points, in which the boundary is free apart from those points. The
set `P` may also hold whole boundary circles, which isotopies then fix; the classes that fix the
boundary form the group relative to the boundary. The topological group of a punctured disc with
its boundary fixed pointwise is in `Canon.Braid.PuncturedDisc`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- The group of self-diffeomorphisms of a manifold, as a subgroup of its group of
self-homeomorphisms: the homeomorphisms that are smooth together with their inverses.


-/
def diffeomorphismGroup (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] : Subgroup (M ≃ₜ M) where
  carrier := {f | ContMDiff I I ∞ f ∧ ContMDiff I I ∞ f.symm}
  one_mem' := ⟨contMDiff_id, contMDiff_id⟩
  mul_mem' := fun hf hg => ⟨hf.1.comp hg.1, hg.2.comp hf.2⟩
  inv_mem' := fun hf => ⟨hf.2, hf.1⟩

variable {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A map `f` is smoothly isotopic to the identity relative to a set `P`: it is the end at time
`1` of a smooth family of diffeomorphisms which starts at the identity and fixes every point of
`P` at all times.



-/
def IsSmoothlyIsotopicToId (I : ModelWithCorners ℝ E H) (P : Set M) (f : M → M) : Prop :=
  ∃ F G : ℝ × M → M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ F ∧ ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ G ∧
    (∀ t x, G (t, F (t, x)) = x) ∧ (∀ t x, F (t, G (t, x)) = x) ∧
    (∀ t, ∀ p ∈ P, F (t, p) = p) ∧ (∀ x, F (0, x) = x) ∧ ∀ x, F (1, x) = f x

namespace IsSmoothlyIsotopicToId

variable {P : Set M}

protected lemma id (P : Set M) : IsSmoothlyIsotopicToId I P id :=
  ⟨Prod.snd, Prod.snd, contMDiff_snd, contMDiff_snd, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

protected lemma comp {f g : M → M} (hf : IsSmoothlyIsotopicToId I P f)
    (hg : IsSmoothlyIsotopicToId I P g) : IsSmoothlyIsotopicToId I P (f ∘ g) := by
  obtain ⟨F, G, hF, hG, hGF, hFG, hP, h0, h1⟩ := hf
  obtain ⟨F', G', hF', hG', hGF', hFG', hP', h0', h1'⟩ := hg
  refine ⟨fun p => F (p.1, F' p), fun p => G' (p.1, G p), hF.comp (contMDiff_fst.prodMk hF'),
    hG'.comp (contMDiff_fst.prodMk hG), fun t x => ?_, fun t x => ?_, fun t p hp => ?_,
    fun x => ?_, fun x => ?_⟩
  · simp only [hGF, hGF']
  · simp only [hFG', hFG]
  · simp only [hP' t p hp, hP t p hp]
  · simp only [h0', h0]
  · simp only [h1', h1, Function.comp_apply]

protected lemma symm {f : M ≃ₜ M} (hf : IsSmoothlyIsotopicToId I P f) :
    IsSmoothlyIsotopicToId I P f.symm := by
  obtain ⟨F, G, hF, hG, hGF, hFG, hP, h0, h1⟩ := hf
  refine ⟨G, F, hG, hF, hFG, hGF, fun t p hp => ?_, fun x => ?_, fun x => ?_⟩
  · conv_lhs => rw [← hP t p hp, hGF]
  · conv_lhs => rw [← h0 x, hGF]
  · have hx : F (1, f.symm x) = x := by rw [h1, f.apply_symm_apply]
    conv_lhs => rw [← hx, hGF]

protected lemma conj {f : M → M} (hf : IsSmoothlyIsotopicToId I P f) {g : M ≃ₜ M}
    (hg : g ∈ diffeomorphismGroup I M) (hgP : g '' P = P) :
    IsSmoothlyIsotopicToId I P (g ∘ f ∘ g.symm) := by
  obtain ⟨F, G, hF, hG, hGF, hFG, hP, h0, h1⟩ := hf
  refine ⟨fun p => g (F (p.1, g.symm p.2)), fun p => g (G (p.1, g.symm p.2)),
    hg.1.comp (hF.comp (contMDiff_fst.prodMk (hg.2.comp contMDiff_snd))),
    hg.1.comp (hG.comp (contMDiff_fst.prodMk (hg.2.comp contMDiff_snd))),
    fun t x => ?_, fun t x => ?_, fun t p hp => ?_, fun x => ?_, fun x => ?_⟩
  · simp [hGF]
  · simp [hFG]
  · have hp' : g.symm p ∈ P := by
      rw [← hgP] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      simpa using hq
    simp [hP t _ hp']
  · simp [h0]
  · simp [h1]

end IsSmoothlyIsotopicToId

variable [FiniteDimensional ℝ E] [IsManifold I 1 M]

private lemma isOrientationPreserving_symm {o : ManifoldOrientation I M} {f : M ≃ₜ M}
    (hf : f ∈ diffeomorphismGroup I M) (ho : IsOrientationPreserving o o f) :
    IsOrientationPreserving o o f.symm := fun y => by
  have h := ho (f.symm y)
  rw [f.apply_symm_apply] at h
  refine h.symm fun v => ?_
  have hc : mfderiv I I (f ∘ f.symm) y =
      (mfderiv I I f (f.symm y)).comp (mfderiv I I f.symm y) :=
    mfderiv_comp y (hf.1.mdifferentiable (by simp) _) (hf.2.mdifferentiable (by simp) y)
  rw [show (f ∘ f.symm : M → M) = id from funext f.apply_symm_apply, mfderiv_id] at hc
  exact (congrArg (fun L : E →L[ℝ] E => L v) hc).symm

/-- The group of orientation preserving diffeomorphisms of `M` that carry the set `P` of marked
points onto itself; the marked points may be permuted.



-/
def markedDiffeomorphismGroup (o : ManifoldOrientation I M) (P : Set M) : Subgroup (M ≃ₜ M) where
  carrier := {f | f ∈ diffeomorphismGroup I M ∧ IsOrientationPreserving o o f ∧ f '' P = P}
  one_mem' := ⟨one_mem _, isOrientationPreserving_id o, Set.image_id P⟩
  mul_mem' := fun {f g} hf hg => ⟨mul_mem hf.1 hg.1,
    hf.2.1.comp hg.2.1 (hf.1.1.mdifferentiable (by simp)) (hg.1.1.mdifferentiable (by simp)), by
      rw [show ⇑(f * g) = f ∘ g from rfl, Set.image_comp, hg.2.2, hf.2.2]⟩
  inv_mem' := fun {f} hf => ⟨inv_mem hf.1, isOrientationPreserving_symm hf.1 hf.2.1, by
    conv_lhs => rw [← hf.2.2]
    exact f.symm_image_image P⟩

/-- The diffeomorphisms in `markedDiffeomorphismGroup o P` that are smoothly isotopic to the
identity relative to `P`, by which the mapping class group divides.



-/
def isotopicToIdSubgroup (o : ManifoldOrientation I M) (P : Set M) :
    Subgroup (markedDiffeomorphismGroup o P) where
  carrier := {f | IsSmoothlyIsotopicToId I P (f : M ≃ₜ M)}
  one_mem' := IsSmoothlyIsotopicToId.id P
  mul_mem' := fun hf hg => hf.comp hg
  inv_mem' := fun hf => hf.symm

instance (o : ManifoldOrientation I M) (P : Set M) : (isotopicToIdSubgroup o P).Normal where
  conj_mem _ hf g := hf.conj g.2.1 g.2.2.2

/-- The permutation of the marked points made by a diffeomorphism that preserves them. -/
def MappingClassGroup.markedPerm (o : ManifoldOrientation I M) (P : Set M) :
    markedDiffeomorphismGroup o P →* Equiv.Perm P where
  toFun f := ((f : M ≃ₜ M).toEquiv.image P).trans (Equiv.setCongr f.2.2.2)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The mapping class group of the oriented manifold `M` with marked points `P`: the orientation
preserving diffeomorphisms carrying `P` onto itself, modulo those smoothly isotopic to the
identity relative to `P`.



-/
def MappingClassGroup (o : ManifoldOrientation I M) (P : Set M) : Type _ :=
  markedDiffeomorphismGroup o P ⧸ isotopicToIdSubgroup o P
deriving Group

namespace MappingClassGroup

variable (o : ManifoldOrientation I M) (P : Set M)

/-- The mapping class of an orientation preserving diffeomorphism that preserves the marked
points.



-/
def mk : markedDiffeomorphismGroup o P →* MappingClassGroup o P :=
  QuotientGroup.mk' _

lemma mk_surjective : Function.Surjective (mk o P) :=
  QuotientGroup.mk'_surjective _

variable {o P}

lemma mk_eq_one_iff {f : markedDiffeomorphismGroup o P} :
    mk o P f = 1 ↔ IsSmoothlyIsotopicToId I P (f : M ≃ₜ M) :=
  QuotientGroup.eq_one_iff _

lemma mk_eq_mk_iff {f g : markedDiffeomorphismGroup o P} :
    mk o P f = mk o P g ↔ IsSmoothlyIsotopicToId I P ((f : M ≃ₜ M).symm ∘ (g : M ≃ₜ M)) :=
  QuotientGroup.eq

variable (o P)

/-- The permutation of the marked points induced by a mapping class.

-/
def perm : MappingClassGroup o P →* Equiv.Perm P :=
  QuotientGroup.lift _ (markedPerm o P) fun f hf => by
    obtain ⟨F, G, -, -, -, -, hP, -, h1⟩ := hf
    ext p
    exact (h1 p).symm.trans (hP 1 p (by simp))

@[simp]
lemma coe_perm_mk_apply (f : markedDiffeomorphismGroup o P) (p : P) :
    (perm o P (mk o P f) p : M) = (f : M ≃ₜ M) p :=
  rfl

end MappingClassGroup

end Canon
