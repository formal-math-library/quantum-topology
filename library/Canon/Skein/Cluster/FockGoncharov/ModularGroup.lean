import Canon.Skein.Cluster.FockGoncharov.Mutation
import Mathlib.CategoryTheory.ConnectedComponents
import Mathlib.CategoryTheory.Groupoid.FreeGroupoid


noncomputable section

open CategoryTheory

namespace ClusterEnsemble

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ] (K : Type*) [CommRing K]

namespace LatticeSeed

structure Iso (s t : LatticeSeed I Λ) where
  σ : Equiv.Perm I
  frozen_iff : ∀ a, σ a ∈ t.frozen ↔ a ∈ s.frozen
  d_eq : ∀ a, t.d (σ a) = s.d a
  form_eq : ∀ a b, t.form (t.basis (σ a)) (t.basis (σ b)) = s.form (s.basis a) (s.basis b)

inductive ClusterStep (s : LatticeSeed I Λ) : LatticeSeed I Λ → Type
  | mutate (k : I) (hk : k ∉ s.frozen) : ClusterStep s (s.mutate k hk)
  | iso {t : LatticeSeed I Λ} (e : s.Iso t) : ClusterStep s t

variable {s : LatticeSeed I Λ}

def ClusterStep.label {t : LatticeSeed I Λ} : s.ClusterStep t → I ⊕ Equiv.Perm I
  | .mutate k _ => .inl k
  | .iso e => .inr e.σ

open scoped Classical in
def ClusterStep.xMap : {t : LatticeSeed I Λ} → s.ClusterStep t →
    (Λ →+ Additive Kˣ) → Option (Λ →+ Additive Kˣ)
  | _, .mutate k hk, x => if hx : IsUnit (1 + ((x (s.basis k)).toMul : K)) then
      some (s.xMutation k hk x hx) else none
  | t, .iso e, x => some (x.comp (t.basis.equiv s.basis e.σ.symm).toLinearMap.toAddMonoidHom)

open scoped Classical in
def ClusterStep.aMap : {t : LatticeSeed I Λ} → s.ClusterStep t →
    (s.quasidualLattice →+ Additive Kˣ) → Option (t.quasidualLattice →+ Additive Kˣ)
  | _, .mutate k hk, a =>
      if ha : IsUnit (((s.toSeed.aPlus k (Seed.integral_row hk) fun j => (a (s.quasidualBasis j)).toMul : Kˣ) : K) +
        ((s.toSeed.aMinus k (Seed.integral_row hk) fun j => (a (s.quasidualBasis j)).toMul : Kˣ) : K)) then
      some (s.aMutation k hk a ha) else none
  | t, .iso e, a =>
      some (a.comp (t.quasidualBasis.equiv s.quasidualBasis e.σ.symm).toLinearMap.toAddMonoidHom)

instance instQuiver : Quiver (LatticeSeed I Λ) := ⟨fun s t => LatticeSeed.ClusterStep s t⟩

abbrev ClusterTransformation (s t : LatticeSeed I Λ) : Type := Quiver.Path s t

def ClusterTransformation.word {s : LatticeSeed I Λ} :
    {t : LatticeSeed I Λ} → s.ClusterTransformation t → List (I ⊕ Equiv.Perm I)
  | _, .nil => []
  | _, .cons c e => ClusterTransformation.word c ++ [ClusterStep.label (s := _) e]

def ClusterTransformation.toriMap {s : LatticeSeed I Λ} : {t : LatticeSeed I Λ} →
    s.ClusterTransformation t → ((Λ →+ Additive Kˣ) → Option (Λ →+ Additive Kˣ)) ×
      ((s.quasidualLattice →+ Additive Kˣ) → Option (t.quasidualLattice →+ Additive Kˣ))
  | _, .nil => (some, some)
  | _, .cons c e => (fun x => ((toriMap c).1 x).bind (ClusterStep.xMap (s := _) K e),
      fun a => ((toriMap c).2 a).bind (ClusterStep.aMap (s := _) K e))

def ClusterTransformation.IsTrivial {s : LatticeSeed I Λ} (c : s.ClusterTransformation s) : Prop :=
  ∀ (K : Type) [CommRing K], (∀ x y, (c.toriMap K).1 x = some y → y = x) ∧
    ∀ a b, (c.toriMap K).2 a = some b → b = a

inductive TrivialHomRel : HomRel (Quiver.FreeGroupoid (LatticeSeed I Λ))
  | of {s : LatticeSeed I Λ} (c : s.ClusterTransformation s) (h : c.IsTrivial) :
      TrivialHomRel (composePath ((Quiver.FreeGroupoid.of _).mapPath c)) (𝟙 _)

inductive SpecialRelation (s : LatticeSeed I Λ) :
    List (I ⊕ Equiv.Perm I) → List (I ⊕ Equiv.Perm I) → Prop
  | mutate_mutate (k : I) : SpecialRelation s [.inl k, .inl k] [.inr 1]
  | relabel_one : SpecialRelation s [.inr 1] []
  | relabel_relabel (σ τ : Equiv.Perm I) : SpecialRelation s [.inr σ, .inr τ] [.inr (τ * σ)]
  | relabel_mutate (σ : Equiv.Perm I) (k : I) :
      SpecialRelation s [.inr σ, .inl (σ k)] [.inl k, .inr σ]
  | polygon (a b : I) (p : Fin 4) (hab : a ≠ b)
      (hε : s.toSeed.ε a b * s.toSeed.ε b a = -((p : ℕ) : ℚ)) : SpecialRelation s
        (List.replicate (![4, 5, 6, 8] p) [.inl a, .inr (Equiv.swap a b)]).flatten [.inr 1]

inductive SpecialHomRel : HomRel (Quiver.FreeGroupoid (LatticeSeed I Λ))
  | of {s t : LatticeSeed I Λ} (c c' : s.ClusterTransformation t)
      (h : s.SpecialRelation c.word c'.word) :
      SpecialHomRel (composePath ((Quiver.FreeGroupoid.of _).mapPath c))
        (composePath ((Quiver.FreeGroupoid.of _).mapPath c'))

abbrev _root_.ClusterEnsemble.ClusterModularGroupoid (I : Type) [Fintype I] [DecidableEq I]
    (Λ : Type) [AddCommGroup Λ] : Type := CategoryTheory.Quotient (TrivialHomRel (I := I) (Λ := Λ))

/-- The cluster modular groupoid `G_{|s|}` of a seed `s`: the connected component of `s` in the
groupoid of seeds on `(I, Λ)` and cluster transformations modulo the trivial ones. Its objects
are the seeds equivalent to `s`, and each of its morphisms is the class, modulo `TrivialHomRel`,
of a `ClusterTransformation` between two of them.

Convention: seeds have the index set and lattice of `s`, so `|s|` holds those joined to `s` by cluster transformations. Steps are inverted formally before the trivial transformations are killed; the inverse of each step is then the class of a cluster transformation, so no morphism is added. -/
abbrev _root_.ClusterEnsemble.ClusterModularGroupoid.Component (s : LatticeSeed I Λ) : Type :=
  (CategoryTheory.ConnectedComponents.mk (⟨⟨s⟩⟩ : ClusterModularGroupoid I Λ)).Component

instance _root_.ClusterEnsemble.ClusterModularGroupoid.Component.instGroupoid
    (s : LatticeSeed I Λ) : Groupoid (ClusterModularGroupoid.Component s) :=
  Groupoid.ofFullyFaithfulToGroupoid _ (ObjectProperty.fullyFaithfulι _)

abbrev _root_.ClusterEnsemble.SpecialClusterModularGroupoid (I : Type) [Fintype I] [DecidableEq I]
    (Λ : Type) [AddCommGroup Λ] : Type := CategoryTheory.Quotient (SpecialHomRel (I := I) (Λ := Λ))

abbrev _root_.ClusterEnsemble.SpecialClusterModularGroupoid.Component (s : LatticeSeed I Λ) :
    Type :=
  (CategoryTheory.ConnectedComponents.mk (⟨⟨s⟩⟩ : SpecialClusterModularGroupoid I Λ)).Component

instance _root_.ClusterEnsemble.SpecialClusterModularGroupoid.Component.instGroupoid
    (s : LatticeSeed I Λ) : Groupoid (SpecialClusterModularGroupoid.Component s) :=
  Groupoid.ofFullyFaithfulToGroupoid _ (ObjectProperty.fullyFaithfulι _)

/-- The cluster modular group `Γ_s` of a seed `s`: the group of automorphisms of `s` in the
groupoid whose objects are the seeds on `(I, Λ)` and whose morphisms are the words in the steps,
the seed mutations and the seed isomorphisms, and in their formal inverses, modulo the trivial
cluster transformations.

Convention: the groupoid is written out here: the free groupoid on the steps between all seeds on `(I, Λ)` modulo `TrivialHomRel`; the cluster modular groupoid `G_{|s|}` is its component at `s`, with the same automorphisms of `s`, each the class of a cluster transformation from `s` to `s`. -/
abbrev ClusterModularGroup (s : LatticeSeed I Λ) : Type := Aut (⟨⟨s⟩⟩ : ClusterModularGroupoid I Λ)

abbrev SpecialClusterModularGroup (s : LatticeSeed I Λ) : Type :=
  Aut (⟨⟨s⟩⟩ : SpecialClusterModularGroupoid I Λ)

end LatticeSeed

end ClusterEnsemble
