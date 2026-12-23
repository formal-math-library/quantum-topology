import Canon.Homfly.MarkovTrace.Statements.TangleAlgebra.Sanity
import Canon.Lemmas.Homfly.SkeinLimit
import Canon.Lemmas.MixedLemmas.HomflyTangle.CircleValue
import Canon.Published2.HomflyClosure.Sanity
import Canon.Published2.MortonTraczyk

/-!
# Tests for the map from braids to tangles

* Every braid goes to itself, read as a framed tangle, and this determines the map.
* The theorem of Morton and Traczyk: for `z ≠ 0` the map is bijective, so the algebra of braids is
  the algebra of endomorphisms of a row of upward points.  For `z = 0` it need not be.
* The map is compatible with new strands on the right and with the isomorphisms of both algebras
  with the Hecke algebra.
-/

namespace Published2.MortonTraczyk.Sanity

open Braid.BraidGroup BraidRep CategoryTheory MonoidalCategory TangleB
open ComparisonTheorems.TangleSkein (fieldEquiv fieldEquiv_ofBraid tangleValue)
open MixedLemmas.Homfly (up upPoint)
open Homfly (SkeinAlgebra SkeinCategory)

variable {K : Type*} [Field K] (t v : Kˣ) (z : K) {m n : ℕ}

/-- The class of a braid goes to the class of the same braid among tangles. -/
theorem toTangles_ofBraid (b : Braid.BraidGroup n) :
    toTangles t v z n (SkeinAlgebra.ofBraid (t : K) z b) = TangleAlgebra.ofBraid t⁻¹ v z b :=
  SkeinAlgebra.lift_ofBraid _ _ _ _ b

/-- The class of a braid goes to the class in the skein category of the braid as a framed tangle. -/
theorem toTangles_eq_tangleValue (b : Braid.BraidGroup n) :
    toTangles t v z n (SkeinAlgebra.ofBraid (t : K) z b) =
      tangleValue (SkeinCategory.tangleFunctor t⁻¹ v z _) n (rep up n b).hom :=
  (toTangles_ofBraid t v z b).trans
    (congrArg (fun g : Aut (tensorPow (upPoint t⁻¹ v z) n) => End.of g.hom)
      (mapAutTensorPow_rep (SkeinCategory.tangleFunctor t⁻¹ v z _) up n b)).symm

/-- No other homomorphism keeps the crossings of neighbouring strands. -/
theorem eq_toTangles (f : SkeinAlgebra K (t : K) z n →ₐ[K] TangleAlgebra K t⁻¹ v z n)
    (hf : ∀ i : Fin (n - 1), f (SkeinAlgebra.ofBraid (t : K) z (σ i)) =
      TangleAlgebra.ofBraid t⁻¹ v z (σ i)) : f = toTangles t v z n :=
  SkeinAlgebra.algHom_ext _ _ fun i => (hf i).trans (toTangles_ofBraid t v z _).symm

/-- The `n`-th tensor power of the upward point is the row of `n` upward points. -/
theorem tensorPow_upPoint (n : ℕ) : tensorPow (upPoint t v z) n =
    SkeinCategory.obj t v z (((↑v⁻¹ : K) - v) / z) (List.replicate n false) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (upPoint t v z ⊗ ·) ih

/-- For `z = 0` and `v⁻¹ ≠ v` the map is not injective, as there the algebras of tangles are
zero. -/
theorem not_injective_of_z_eq_zero (hv : (↑v⁻¹ : K) ≠ v) (n : ℕ) :
    ¬ Function.Injective (toTangles t v 0 (n + 1)) := by
  have h := MixedLemmas.smul_id_upPoint t⁻¹ v (0 : K) (((↑v⁻¹ : K) - v) / 0)
  rw [zero_mul, zero_smul] at h
  have h0 : 𝟙 (upPoint t⁻¹ v (0 : K)) = 0 :=
    (smul_eq_zero.1 h.symm).resolve_left (sub_ne_zero.2 hv)
  have h1 : (1 : TangleAlgebra K t⁻¹ v 0 (n + 1)) = 0 := by
    refine (id_whiskerRight (upPoint t⁻¹ v (0 : K)) (tensorPow _ n)).symm.trans ?_
    rw [h0]
    exact MonoidalPreadditive.zero_whiskerRight
  have := subsingleton_of_zero_eq_one h1.symm
  have h := SkeinAlgebra.finrank_eq_factorial (k := n + 1) (t : K) 0 t.ne_zero
  intro hi
  have := hi.subsingleton
  rw [Module.finrank_zero_of_subsingleton] at h
  exact (n + 1).factorial_ne_zero h.symm

variable {z} (hz : z ≠ 0)

include hz in
/-- The theorem of Morton and Traczyk: for `z ≠ 0` the skein algebra of braids is the skein algebra
of tangles. -/
theorem toTangles_bijective (n : ℕ) : Function.Bijective (toTangles t v z n) := by
  obtain ⟨e, he⟩ : ∃ e : SkeinAlgebra K (t : K) z n ≃ₐ[K]
      MixedLemmas.Homfly.TangleAlgebra K t⁻¹ v z n, ∀ b, e (SkeinAlgebra.ofBraid (t : K) z b) =
        MixedLemmas.Homfly.TangleAlgebra.ofBraid t⁻¹ v z b :=
    MixedLemmas.Homfly.TangleAlgebraSanity.exists_algEquiv_skeinAlgebra t⁻¹ v hz.isUnit n
  rw [← eq_toTangles t v z (e.trans (fieldEquiv t⁻¹ v hz n)).toAlgHom fun i =>
    (congrArg _ (he _)).trans (fieldEquiv_ofBraid t⁻¹ v hz n _)]
  exact (e.trans (fieldEquiv t⁻¹ v hz n)).bijective

include hz in
/-- The skein algebra of braids is the algebra of endomorphisms of the row of `n` upward points in
the skein category. -/
theorem exists_algEquiv_end (n : ℕ) :
    ∃ e : SkeinAlgebra K (t : K) z n ≃ₐ[K]
        End (SkeinCategory.obj t⁻¹ v z (((↑v⁻¹ : K) - v) / z) (List.replicate n false)),
      ∀ a, e a = KazhdanWenzl.conjEndAlgEquiv (k := K) (eqToIso (tensorPow_upPoint t⁻¹ v z n))
        (toTangles t v z n a) :=
  ⟨(AlgEquiv.ofBijective _ (toTangles_bijective t v hz n)).trans
    (KazhdanWenzl.conjEndAlgEquiv (k := K) (eqToIso (tensorPow_upPoint t⁻¹ v z n))), fun _ => rfl⟩

/-- The map is compatible with new strands on the right. -/
theorem toTangles_incl (h : m ≤ n) (a : SkeinAlgebra K (t : K) z m) :
    (fieldEquiv t⁻¹ v hz n).symm (toTangles t v z n (SkeinAlgebra.incl (t : K) z h a)) =
      MixedLemmas.Homfly.TangleAlgebra.incl t⁻¹ v z h
        ((fieldEquiv t⁻¹ v hz m).symm (toTangles t v z m a)) := by
  have e (k : ℕ) (i : Fin (k - 1)) : (fieldEquiv t⁻¹ v hz k).symm
      (toTangles t v z k (SkeinAlgebra.ofBraid (t : K) z (σ i))) =
        MixedLemmas.Homfly.TangleAlgebra.ofBraid t⁻¹ v z (σ i) := by
    rw [toTangles_ofBraid, AlgEquiv.symm_apply_eq, fieldEquiv_ofBraid]
  refine DFunLike.congr_fun (SkeinAlgebra.algHom_ext (t : K) z
    (f := ((fieldEquiv t⁻¹ v hz n).symm.toAlgHom.comp (toTangles t v z n)).comp
      (SkeinAlgebra.incl (t : K) z h))
    (g := (MixedLemmas.Homfly.TangleAlgebra.incl t⁻¹ v z h).comp
      ((fieldEquiv t⁻¹ v hz m).symm.toAlgHom.comp (toTangles t v z m))) fun i => ?_) a
  refine (congrArg (fun y => (fieldEquiv t⁻¹ v hz n).symm (toTangles t v z n y))
    (SkeinAlgebra.incl_ofBraid_σ (t : K) z h i)).trans ((e n _).trans ?_)
  exact ((congrArg (MixedLemmas.Homfly.TangleAlgebra.incl t⁻¹ v z h) (e m i)).trans
    (MixedLemmas.incl_ofBraid_σ t⁻¹ v z h i)).symm

/-- The standard isomorphism of the skein algebra of tangles with the Hecke algebra continues the
map to the homomorphism `HomflyClosure.toHecke` from the skein algebra of braids. -/
theorem standardIso_toTangles (s : Kˣ) (hs : (s : K) - (s : K)⁻¹ ≠ 0)
    {φ : MixedLemmas.Homfly.TangleAlgebra K t⁻¹ v ((s : K) - (s : K)⁻¹) n ≃ₐ[K]
      HeckeAlgebraB K ((s : K) ^ 2 - 1) ((s : K) ^ 2) n}
    (hφ : MixedLemmas.Homfly.IsStandardIso (s : K) φ) (b : Braid.BraidGroup n) :
    φ ((fieldEquiv t⁻¹ v hs n).symm (toTangles t v _ n (SkeinAlgebra.ofBraid (t : K) _ b))) =
      HomflyClosure.toHecke t⁻¹ s n (SkeinAlgebra.ofBraid _ _ b) := by
  obtain ⟨u, hu, -, -, hφ⟩ := hφ
  obtain rfl : u = s := Units.ext hu
  let f := φ.toAlgHom.toMonoidHom.comp (MixedLemmas.Homfly.TangleAlgebra.ofBraid t⁻¹ v _)
  let g := (HomflyClosure.toHecke t⁻¹ u n).toMonoidHom.comp (SkeinAlgebra.ofBraid _ _)
  have h : f.toHomUnits = g.toHomUnits := Braid.BraidGroup.hom_ext fun i => Units.ext <| by
    refine (hφ i).trans ?_
    rw [Units.val_inv_eq_inv_val u]
    exact (HomflyClosure.Sanity.toHecke_σ t⁻¹ u i).symm
  rw [toTangles_ofBraid, ← fieldEquiv_ofBraid t⁻¹ v hs, AlgEquiv.symm_apply_apply]
  exact congrArg Units.val (DFunLike.congr_fun h b)

end Published2.MortonTraczyk.Sanity
