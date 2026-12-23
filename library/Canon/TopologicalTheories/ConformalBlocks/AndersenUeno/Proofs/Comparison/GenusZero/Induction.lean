/-
The factors of the glueings of spheres of boxes decide those of all spheres.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Comparison.GenusZero.Factors

/-!
# Induction on the points without a box

For a comparison of labelled spheres which commutes with the glueing of clusters, the factor of a
glueing of two spheres is that of spheres of boxes: a further point without a box is replaced by
a cluster, in a line on the first sphere and in a star on the second.

## Main results

* `FarTopology.ConformalBlocks.SkeinVacua.HasFactor`: all glueings of two pointed
  spheres have one factor.
* `FarTopology.ConformalBlocks.SkeinVacua.hasFactor_of_boxy_right`,
  `FarTopology.ConformalBlocks.SkeinVacua.hasFactor_of_boxy_left`: the two inductions.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface
open ModularFunctor (LabelSet)
open scoped TensorProduct DirectSum Manifold ContDiff

namespace FarTopology.ConformalBlocks.SkeinVacua

variable {Λ : Type} [LabelSet Λ] [Finite Λ] {V W : BordismB.ModularFunctor Λ} {β : Λ}

/-- Every glueing of `A` at `a` with `B` at `b` to a sphere has the factor `t`. -/
def HasFactor (J : ∀ X : Labeled Λ, V.obj X →ₗ[ℂ] W.obj X) (A : Labeled Λ)
    (a : A.toMarkedSurface.points) (B : Labeled Λ) (b : B.toMarkedSurface.points) (t : ℂ) :
    Prop :=
  ∀ (Z : Labeled Λ) (c : _)
    (G : (A.toMarkedSurface.union B.toMarkedSurface).Glueing (sumInl _ _ a) (sumInr _ _ b) c
      Z.toMarkedSurface) (h : IsPairLabelling G),
    IsSphere Z.toMarkedSurface → IsPairCompatible h t (J A) (J B) (J Z)

variable (hV : HasSymmetricUnion V) (hW : HasSymmetricUnion W) {D : BoxData V W β}
  {J : ∀ X : Labeled Λ, V.obj X →ₗ[ℂ] W.obj X} (hJ : ∀ r, IsClusterExtension D r J)

include hV hW hJ in
/-- **The factor with a sphere of boxes on the right decides.** -/
theorem hasFactor_of_boxy_right {A : Labeled Λ} (hA : IsSphere A.toMarkedSurface)
    {a : A.toMarkedSurface.points} {t : ℂ}
    (hbase : ∀ B b, IsBoxy β B b → HasFactor J A a B b t) :
    ∀ (B : Labeled Λ) (b : B.toMarkedSurface.points), IsSphere B.toMarkedSurface →
      HasFactor J A a B b t := by
  intro B
  induction hn : nonBox β B using Nat.strong_induction_on generalizing B with | h n ih => ?_
  intro b hB
  by_cases hi : IsBoxy β B b
  · exact hbase B b hi
  obtain ⟨i, hib, hiβ⟩ : ∃ i, i ≠ b ∧ B.label i ≠ β := by
    by_contra! h
    exact hi ⟨hB, h⟩
  intro AB d H k hAB
  obtain ⟨CB, e, GC, hC, hCB⟩ := exists_isPairLabelling (D.cluster (LabelSet.dual (B.label i))) B
    (D.isBoxy _).1 hB (D.point _) i (by rw [D.label_point, LabelSet.dual_dual])
  obtain ⟨b', hb', -⟩ := hC.exists_point_inr (x := b) (Ne.symm hib)
  obtain ⟨i', hi', hli'⟩ := k.exists_point_inr hib
  obtain ⟨Z, c₂, d₁, G', h', H', k', hZ, hid⟩ :=
    exists_pairComponent_leftComm (D.isBoxy _).1 hA hB hib hC k hb' hi'
  have := D.nontrivial (LabelSet.dual (B.label i))
  have hl := nonBox_of_pair hC (D.isBoxy _).2 hiβ
  have hrec : IsPairCompatible k' t (J A) (J CB) (J Z) :=
    ih _ (hn ▸ (by omega : nonBox β CB < nonBox β B)) CB rfl b' hCB Z d₁ H' k' hZ
  have h₁ := (hJ _).cluster _ B CB i e GC hC hB hCB hiβ le_rfl
  have h₃ := (hJ _).cluster _ AB Z i' c₂ G' h' hAB hZ (hli'.trans_ne hiβ) le_rfl
  have key := factor_of_star hid hV hW (D.bijective _).injective h₁ hrec one_ne_zero h₃
  rwa [one_mul, div_one] at key

include hJ in
/-- **The factors of the spheres of boxes on the left decide**: for every label of the glued
point of the first sphere. -/
theorem hasFactor_of_boxy_left {μ : Λ} {t : ℂ}
    (hbase : ∀ A a, IsBoxy β A a → A.label a = μ → ∀ B b, IsSphere B.toMarkedSurface →
      HasFactor J A a B b t) :
    ∀ (A : Labeled Λ) (a : A.toMarkedSurface.points), IsSphere A.toMarkedSurface → A.label a = μ →
      ∀ (B : Labeled Λ) (b : B.toMarkedSurface.points), IsSphere B.toMarkedSurface →
        HasFactor J A a B b t := by
  intro A
  induction hn : nonBox β A using Nat.strong_induction_on generalizing A with | h n ih => ?_
  intro a hA hμ B b hB
  by_cases hi : IsBoxy β A a
  · exact hbase A a hi hμ B b hB
  obtain ⟨i, hia, hiβ⟩ : ∃ i, i ≠ a ∧ A.label i ≠ β := by
    by_contra! h
    exact hi ⟨hA, h⟩
  intro AB d H k hAB
  obtain ⟨CA, e, GC, hC, hCA⟩ := exists_isPairLabelling (D.cluster (LabelSet.dual (A.label i))) A
    (D.isBoxy _).1 hA (D.point _) i (by rw [D.label_point, LabelSet.dual_dual])
  obtain ⟨a', ha', hla'⟩ := hC.exists_point_inr (x := a) (Ne.symm hia)
  obtain ⟨j', hj', hlj'⟩ := k.exists_point_inl hia
  obtain ⟨Z, c₂, d₁, G', h', H', k', hZ, hid⟩ :=
    exists_pairComponent_assoc (D.isBoxy _).1 hA hB hia hC k ha' hj'
  have := D.nontrivial (LabelSet.dual (A.label i))
  have hl := nonBox_of_pair hC (D.isBoxy _).2 hiβ
  have hrec : IsPairCompatible k' t (J CA) (J B) (J Z) :=
    ih _ (hn ▸ (by omega : nonBox β CA < nonBox β A)) CA rfl a' hCA (hla'.trans hμ) B b hB Z d₁
      H' k' hZ
  have h₁ := (hJ _).cluster _ A CA i e GC hC hA hCA hiβ le_rfl
  have h₃ := (hJ _).cluster _ AB Z j' c₂ G' h' hAB hZ (hlj'.trans_ne hiβ) le_rfl
  have key := factor_of_line hid (D.bijective _).injective h₁ hrec one_ne_zero h₃
  rwa [one_mul, div_one] at key

end FarTopology.ConformalBlocks.SkeinVacua
