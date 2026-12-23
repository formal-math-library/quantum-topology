import Canon.Skein.Surface.Triangulation.Ideal
import Canon.Skein.Link.FramedSubmanifold
import Canon.Skein.Graph.Basic
import Canon.Topology.Knot.Clasper.Basic
import Canon.Topology.Knot.BranchedCover
import Canon.Topology.Knot.FiniteType.JacobiDiagram.Space


noncomputable section
open Set unitInterval Topology
open scoped Manifold

local notation "½" => (⟨1 / 2, by norm_num, by norm_num⟩ : I)
local notation "𝕊³" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

namespace CombinatorialTriangulation
def idealTriangleSpine : Set (stdSimplex ℝ (Fin 3)) :=
  {x | x ∈ idealTriangle ∧ ∃ i, x.1 (i + 1) = x.1 (i + 2) ∧ x.1 (i + 2) ≤ x.1 i}
namespace SplitRealization
variable {Δ : CombinatorialTriangulation} {F : Type*} [TopologicalSpace F]
  (R : Δ.SplitRealization F) (f : Δ.Face)
def faceImage (A : Set (stdSimplex ℝ (Fin 3))) : Set F :=
  {z | ∃ p : {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1}, p.1 ∈ A ∧ R.toFun (.inl ⟨f, p⟩) = z}
inductive MoveKind | uTurnI | uTurnII | swapSameSides | swapOtherSides | kinks
end SplitRealization
end CombinatorialTriangulation
structure DoubleBranchedCover (L : Set 𝕊³) where
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  proj : carrier → 𝕊³
  isBranchedCoveringOverLink : IsBranchedCoveringOverLink L proj
  ncard_fiber : ∀ x ∉ L, (proj ⁻¹' {x}).ncard = 2
  existsUnique : ∀ x ∈ L, ∃! y, proj y = x
attribute [instance] DoubleBranchedCover.topologicalSpace
def halfTwistSet {M : Type*} (b : I × I → M) (π : M → ℂ) : Set I :=
  {t | ¬ Function.Injective fun s => π (b (t, s))}
def Clasper.IsBlackboard {P : LinkPattern 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ)} {γ : P.Link} (G : Clasper γ) :
    Prop :=
  (∀ c z, ∃ U ∈ 𝓝 z, InjOn (Prod.fst ∘ G.piece c) U) ∧
    ∀ e, (halfTwistSet (G.band e).toFun Prod.fst).Finite ∧
    ∀ p : I × I, p.1 ∉ halfTwistSet (G.band e).toFun Prod.fst →
      ∃ U ∈ 𝓝 p, InjOn (Prod.fst ∘ (G.band e).toFun) U
namespace JacobiDiagram
variable {X : TangleSkeleton} {Y : Type*}

def HalfEdge.decorate (y : Y) : HalfEdge X Unit → HalfEdge X Y
  | .inner v k => .inner v k
  | .leg _ n => .leg y n
  | .foot j t => .foot j t

def decorate (y : Y) (D : JacobiDiagram X Unit) : JacobiDiagram X Y :=
  have hinj : Function.Injective (HalfEdge.decorate (X := X) y) := by
    rintro (⟨v, k⟩ | ⟨⟨⟩, n⟩ | ⟨j, t⟩) (⟨v', k'⟩ | ⟨⟨⟩, n'⟩ | ⟨j', t'⟩) h <;>
      simp_all only [HalfEdge.decorate, HalfEdge.inner.injEq, HalfEdge.leg.injEq,
        HalfEdge.foot.injEq, reduceCtorEq, true_and]
  { ends := D.ends.map ⟨_, hinj⟩
    pair := Function.extend (HalfEdge.decorate y) (HalfEdge.decorate y ∘ D.pair) id
    pair_pair := fun e => by
      by_cases he : ∃ a, HalfEdge.decorate y a = e
      · obtain ⟨a, rfl⟩ := he
        simp only [hinj.extend_apply, Function.comp_apply, D.pair_pair]
      · rw [Function.extend_apply' _ _ _ he, id, Function.extend_apply' _ _ _ he, id]
    pair_eq_self := fun e => by
      by_cases he : ∃ a, HalfEdge.decorate y a = e
      · obtain ⟨a, rfl⟩ := he
        simp only [hinj.extend_apply, Function.comp_apply, hinj.eq_iff, D.pair_eq_self,
          Finset.mem_map_mk]
      · rw [Function.extend_apply' _ _ _ he, id]
        simp only [true_iff, Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
        exact fun a _ h => he ⟨a, h⟩
    inner_mem := fun v k k' h => by
      have := Finset.mem_map' ⟨_, hinj⟩ (a := .inner v k) (s := D.ends)
      have h' := Finset.mem_map' ⟨_, hinj⟩ (a := .inner v k') (s := D.ends)
      exact h'.2 (D.inner_mem v k k' (this.1 h)) }

end JacobiDiagram

namespace JacobiSpace

open JacobiDiagram in
def decorate (R : Type*) [CommRing R] {Y : Type*} (y : Y) :
    JacobiSpace R (.twist 0) Unit →ₗ[R] JacobiSpace R (.twist 0) Y :=
  Submodule.mapQ _ _ (Finsupp.lmapDomain R R (JacobiDiagram.decorate y)) <| by
      classical
      have hinj : Function.Injective (HalfEdge.decorate (X := .twist 0) y) := by
        rintro (⟨v, k⟩ | ⟨⟨⟩, n⟩ | ⟨j, t⟩) (⟨v', k'⟩ | ⟨⟨⟩, n'⟩ | ⟨j', t'⟩) h <;>
          simp_all only [HalfEdge.decorate, HalfEdge.inner.injEq, HalfEdge.leg.injEq,
            HalfEdge.foot.injEq, reduceCtorEq, true_and]
      have hpair : ∀ (D : JacobiDiagram (.twist 0) Unit) a,
          (D.decorate y).pair (HalfEdge.decorate y a) = HalfEdge.decorate y (D.pair a) :=
        fun _ _ => hinj.extend_apply _ _ _
      have hpair' : ∀ (D : JacobiDiagram (.twist 0) Unit) {e : HalfEdge (.twist 0) Y},
          e ∉ range (HalfEdge.decorate y) → (D.decorate y).pair e = e :=
        fun _ _ he => Function.extend_apply' _ _ _ he
      have hmem : ∀ (D : JacobiDiagram (.twist 0) Unit) a,
          HalfEdge.decorate y a ∈ (D.decorate y).ends ↔ a ∈ D.ends :=
        fun _ _ => Finset.mem_map' ⟨_, hinj⟩
      have hrel : ∀ {D D' : JacobiDiagram (.twist 0) Unit}
          {ρ : Equiv.Perm (HalfEdge (.twist 0) Unit)} {τ : Equiv.Perm (HalfEdge (.twist 0) Y)},
          IsRelabel ρ D D' →
          (∀ a, τ (HalfEdge.decorate y a) = HalfEdge.decorate y (ρ a)) →
          (∀ e ∉ range (HalfEdge.decorate y), τ e = e) →
          IsRelabel τ (D.decorate y) (D'.decorate y) := by
        intro D D' ρ τ h hτ hτ' e
        by_cases he : e ∈ range (HalfEdge.decorate y)
        · obtain ⟨a, rfl⟩ := he
          rw [hτ, hpair, hpair, hτ, h]
        · rw [hτ' e he, hpair' D he, hpair' D' he, hτ' e he]
      have hnot : ∀ {e : HalfEdge (.twist 0) Y}, e ∉ range (HalfEdge.decorate y) →
          ∃ y' n, y' ≠ y ∧ e = .leg y' n := by
        rintro (⟨v, k⟩ | ⟨y', n⟩ | ⟨j, t⟩) he
        · exact absurd ⟨.inner v k, rfl⟩ he
        · refine ⟨y', n, fun h => he ⟨.leg () n, ?_⟩, rfl⟩
          rw [h]; rfl
        · exact absurd ⟨.foot j t, rfl⟩ he
      have hAS : ∀ {D D' : JacobiDiagram (.twist 0) Unit}, IsAS D D' →
          IsAS (D.decorate y) (D'.decorate y) := by
        intro D D' h
        obtain ⟨v, hv, hr⟩ := h
        refine ⟨v, (hmem D (.inner v 0)).2 hv, ?_⟩
        apply hrel hr
        · clear hrel hnot hmem hpair hpair' hinj
          rintro (⟨v', k⟩ | ⟨⟨⟩, n⟩ | ⟨j, t⟩) <;> simp only [Equiv.swap_apply_def] <;> split_ifs <;>
            simp_all only [Fin.isValue, HalfEdge.decorate, HalfEdge.inner.injEq, not_and,
              Fin.reduceEq, and_false, not_false_eq_true, not_true_eq_false, imp_false, imp_self,
              implies_true, reduceCtorEq]
        · intro e he
          classical
          obtain ⟨y', n, -, rfl⟩ := hnot he
          exact Equiv.swap_apply_of_ne_of_ne nofun nofun
      have hIHX : ∀ {D₁ D₂ D₃ : JacobiDiagram (.twist 0) Unit}, IsIHX D₁ D₂ D₃ →
          IsIHX (D₁.decorate y) (D₂.decorate y) (D₃.decorate y) := by
        intro D₁ D₂ D₃ h
        obtain ⟨u, w, huw, hp, h₁, h₂⟩ := h
        have hwu : w ≠ u := huw.symm
        refine ⟨u, w, huw, ?_, ?_, ?_⟩
        · rw [show HalfEdge.inner (X := .twist 0) (Y := Y) u 0 = HalfEdge.decorate y (.inner u 0)
            from rfl, hpair, hp]; rfl
        all_goals
          first | apply hrel h₁ | apply hrel h₂
          · rintro (⟨v', k⟩ | ⟨⟨⟩, n⟩ | ⟨j, t⟩)
            · by_cases h1 : v' = u
              · subst h1
                fin_cases k <;> simp only [Fin.isValue, HalfEdge.decorate, Fin.reduceFinMk,
                  Fin.zero_eta, Fin.mk_one, Equiv.Perm.coe_mul, Function.comp_apply,
                  Equiv.swap_apply_left, Equiv.swap_apply_def, HalfEdge.inner.injEq, hwu, huw,
                  and_true, and_false, ↓reduceIte, Fin.reduceEq, and_self, zero_ne_one]
              · by_cases h2 : v' = w
                · subst h2
                  fin_cases k <;> simp only [Fin.isValue, HalfEdge.decorate, Fin.reduceFinMk,
                    Fin.zero_eta, Fin.mk_one, Equiv.Perm.coe_mul, Function.comp_apply,
                    Equiv.swap_apply_right, Equiv.swap_apply_def, HalfEdge.inner.injEq, h1,
                    and_true, and_false, ↓reduceIte, Fin.reduceEq, and_self, zero_ne_one]
                · simp only [Fin.isValue, HalfEdge.decorate, Equiv.Perm.coe_mul,
                    Function.comp_apply, Equiv.swap_apply_def, HalfEdge.inner.injEq, h1, false_and,
                    ↓reduceIte, h2]
            all_goals simp only [Fin.isValue, HalfEdge.decorate, Equiv.Perm.coe_mul,
              Function.comp_apply, Equiv.swap_apply_def, reduceCtorEq, ↓reduceIte]
          · intro e he
            classical
            obtain ⟨y', n, -, rfl⟩ := hnot he
            simp only [Equiv.Perm.mul_apply]
            rw [Equiv.swap_apply_of_ne_of_ne (x := HalfEdge.leg y' n) (by exact nofun)
              (by exact nofun)]
            exact Equiv.swap_apply_of_ne_of_ne nofun nofun
      have hIso : ∀ {D D' : JacobiDiagram (.twist 0) Unit}, IsIso D D' →
          IsIso (D.decorate y) (D'.decorate y) := by
        intro D D' h
        classical
        obtain ⟨ρ, hρ, hv, hl, φ, hf, harc, hcirc⟩ := h
        let f := Equiv.ofInjective _ hinj
        have hτ : ∀ a, ρ.extendDomain f (HalfEdge.decorate y a) = HalfEdge.decorate y (ρ a) :=
          fun a => Equiv.Perm.extendDomain_apply_image ρ f a
        have hτ' : ∀ e ∉ range (HalfEdge.decorate (X := .twist 0) y), ρ.extendDomain f e = e :=
          fun e he => Equiv.Perm.extendDomain_apply_not_subtype ρ f he
        have hfoot : ∀ j t, HalfEdge.foot (X := .twist 0) (Y := Y) j t ∈ (D.decorate y).ends ↔
            .foot j t ∈ D.ends := fun j t => hmem D (.foot j t)
        refine ⟨ρ.extendDomain f, hrel hρ hτ hτ', fun v => ?_, fun y' n => ?_, φ,
          fun j t => ?_, fun a s t hs ht => harc a s t ((hfoot _ _).1 hs) ((hfoot _ _).1 ht),
          fun j s t u hs ht hu => hcirc j s t u ((hfoot _ _).1 hs) ((hfoot _ _).1 ht)
            ((hfoot _ _).1 hu)⟩
        · obtain ⟨w, r, hw⟩ := hv v
          exact ⟨w, r, fun k => (hτ (.inner v k)).trans (by rw [hw]; rfl)⟩
        · by_cases hy : y' = y
          · subst hy
            obtain ⟨m, hm⟩ := hl () n
            exact ⟨m, (hτ (.leg () n)).trans (by rw [hm]; rfl)⟩
          · refine ⟨n, hτ' _ ?_⟩
            rintro ⟨(⟨v, k⟩ | ⟨⟨⟩, m⟩ | ⟨j, t⟩), h⟩ <;>
              simp only [HalfEdge.decorate, reduceCtorEq, HalfEdge.leg.injEq] at h
            exact hy h.1.symm
        · exact (hτ (.foot j t)).trans (by rw [hf]; rfl)
      refine Submodule.span_le.2 fun r hr => ?_
      simp only [SetLike.mem_coe, Submodule.mem_comap, Finsupp.lmapDomain_apply]
      refine Submodule.subset_span ?_
      induction hr with
      | iso h => simpa only [Finsupp.mapDomain_sub, Finsupp.mapDomain_single, mem_ofPred_eq]
           using JacobiDiagram.Relator.iso (hIso h)
      | as ha h => simpa only [Finsupp.mapDomain_add, Finsupp.mapDomain_single, mem_ofPred_eq]
           using JacobiDiagram.Relator.as ha (hAS h)
      | ihx ha h => simpa only [Finsupp.mapDomain_add, Finsupp.mapDomain_single, mem_ofPred_eq]
           using JacobiDiagram.Relator.ihx ha (hIHX h)
      | stu h =>
        obtain ⟨v, j, -⟩ := h
        exact (j.elim (fun i => i.elim0) fun i => i.elim0)

end JacobiSpace
