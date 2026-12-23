/-
The link module of the Temperley–Lieb algebra: the free module on the link states, the halves of
diagrams, on which the diagrams act by concatenation.
-/
import Canon.TemperleyLieb.Algebra
import Canon.Lemmas.TemperleyLieb.TopHalf
import Canon.Lemmas.TemperleyLieb.TLBasic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Algebra.Hom

namespace TemperleyLiebB

universe u

/-- The top half of a diagram, as it is left at the top edge when the diagram is cut between its
two edges: the map on the top points that sends a point to the other end of its arc when that is
again a top point, and to itself when its arc goes to the bottom edge and is cut. -/
def Diagram.top {m n : ℕ} (d : Diagram m n) (j : Fin n) : Fin n :=
  Sum.elim (fun _ => j) (fun j' => j') (d.1 (Sum.inr j))

/-- A link state on `n` points: the top half of a diagram with `n` points on each edge. It is
recorded by the map on the `n` points that exchanges the two ends of each link and fixes each
defect. -/
def LinkState (n : ℕ) : Type :=
  {s : Fin n → Fin n // ∃ d : Diagram n n, d.top = s}

instance LinkState.decidableEq (n : ℕ) : DecidableEq (LinkState n) := by
  unfold LinkState
  infer_instance

instance LinkState.fintype (n : ℕ) : Fintype (LinkState n) := by
  unfold LinkState
  infer_instance

/-- The link state cut from a diagram with `n` points on each edge: its top half. -/
def Diagram.linkState {n : ℕ} (d : Diagram n n) : LinkState n :=
  ⟨d.top, d, rfl⟩

/-- Stacking a diagram `d` on a diagram with top half `s` gives a link state and a number of
closed loops that are the same for every diagram with top half `s`. -/
theorem LinkState.exists_concat {n : ℕ} (s : LinkState n) (d : Diagram n n) :
    ∃ r : LinkState n × ℕ,
      ∀ D : Diagram n n, D.top = s.1 → ((D.comp d).linkState, D.loops d) = r := by
  obtain ⟨D₀, h₀⟩ := s.2
  refine ⟨((D₀.comp d).linkState, D₀.loops d), fun D hD => ?_⟩
  have h : ∀ j, topHalf D.1 j = topHalf D₀.1 j := fun j =>
    (congrFun hD j).trans (congrFun h₀ j).symm
  obtain ⟨h1, h2⟩ := stack_topHalf_congr D.isPairing D₀.isPairing d.isPairing h
  exact Prod.ext (Subtype.ext (funext h2)) h1

/-- Concatenation of a diagram with a link state: the link state cut from the diagram `d` stacked
on a diagram whose top half is the link state `s`, together with the number of closed loops that
are formed; both are the same for all diagrams with top half `s`. -/
noncomputable def LinkState.concat {n : ℕ} (s : LinkState n) (d : Diagram n n) :
    LinkState n × ℕ :=
  (s.exists_concat d).choose

/-- Concatenation, computed with any diagram from which the link state is cut. -/
theorem LinkState.concat_eq {n : ℕ} (s : LinkState n) (D : Diagram n n) (hD : D.top = s.1)
    (d : Diagram n n) : s.concat d = ((D.comp d).linkState, D.loops d) :=
  ((s.exists_concat d).choose_spec D hD).symm

variable (k : Type u) [CommRing k] (δ : k)

/-- The action of the combinations of diagrams on the combinations of link states: the bilinear
extension of concatenation, in which every closed loop gives a factor `δ`. -/
noncomputable def linkAct (n : ℕ) :
    (Diagram n n →₀ k) →ₗ[k] (LinkState n →₀ k) →ₗ[k] (LinkState n →₀ k) :=
  Finsupp.lift _ k _ fun d => Finsupp.lift _ k _ fun s =>
    Finsupp.single (s.concat d).1 (δ ^ (s.concat d).2)

/-- The action of a diagram with a coefficient on a link state with a coefficient. -/
theorem linkAct_single_single {n : ℕ} (d : Diagram n n) (s : LinkState n) (r t : k) :
    linkAct k δ n (Finsupp.single d r) (Finsupp.single s t) =
      Finsupp.single (s.concat d).1 (r * t * δ ^ (s.concat d).2) := by
  simp [linkAct, mul_assoc]

/-- The identity diagram acts as the identity. -/
theorem linkAct_id (n : ℕ) :
    linkAct k δ n (Finsupp.single (Diagram.id n) 1) = LinearMap.id := by
  refine LinearMap.ext fun v => ?_
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v₁ v₂ h₁ h₂ => rw [map_add, h₁, h₂, map_add]
  | single s t =>
    rw [linkAct_single_single, s.concat_eq _ s.2.choose_spec, Diagram.comp_id,
      Diagram.loops_id_right, pow_zero, mul_one, one_mul, LinearMap.id_apply]
    exact congrArg (fun x => Finsupp.single x t) (Subtype.ext s.2.choose_spec)

/-- The action is multiplicative: stacking is associative. -/
theorem linkAct_compose (n : ℕ) (x y : Diagram n n →₀ k) :
    linkAct k δ n (compose δ y x) = (linkAct k δ n x).comp (linkAct k δ n y) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add, LinearMap.add_comp]
  | single a r =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ =>
      rw [map_add, LinearMap.add_apply, map_add, h₁, h₂, map_add, LinearMap.comp_add]
    | single b t =>
      refine LinearMap.ext fun v => ?_
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add v₁ v₂ h₁ h₂ => rw [map_add, h₁, h₂, map_add]
      | single s c =>
        rw [compose_single_single, LinearMap.comp_apply, linkAct_single_single,
          linkAct_single_single, linkAct_single_single, s.concat_eq _ s.2.choose_spec b,
          s.concat_eq _ s.2.choose_spec (b.comp a),
          LinkState.concat_eq _ (s.2.choose.comp b) rfl a, Diagram.comp_assoc]
        congr 1
        have := Diagram.loops_assoc s.2.choose b a
        calc t * r * δ ^ b.loops a * c * δ ^ s.2.choose.loops (b.comp a)
            = r * t * c * δ ^ (b.loops a + s.2.choose.loops (b.comp a)) := by rw [pow_add]; ring
          _ = r * t * c * δ ^ (s.2.choose.loops b + (s.2.choose.comp b).loops a) := by rw [this]
          _ = r * (t * c * δ ^ s.2.choose.loops b) * δ ^ (s.2.choose.comp b).loops a := by
            rw [pow_add]; ring

/-- The action of the Temperley–Lieb algebra on the combinations of link states, as a
homomorphism of algebras to the linear endomorphisms. -/
noncomputable def linkRep (n : ℕ) : TL k δ n →ₐ[k] Module.End k (LinkState n →₀ k) :=
  AlgHom.ofLinearMap (linkAct k δ n) (linkAct_id k δ n) (linkAct_compose k δ n)

/-- The link module `M_n` of the Temperley–Lieb algebra on `n` strands with loop value `δ`: the
free `k`-module with basis the link states on `n` points, with any number of links, made a left
module over the Temperley–Lieb algebra by concatenation. A diagram acts on a link state by being
stacked on it: matching points are joined and the shared edge is erased, which gives a link
state, and every closed loop gives a factor `δ`. The action is extended bilinearly.

See more: ridout-saint-aubin-temperley-lieb p.11
See more: ridout-saint-aubin-temperley-lieb p.12
See more: ridout-saint-aubin-temperley-lieb p.5
Convention: a link state is the top half of an `n`-diagram, as the map on `n` points exchanging the ends of each link and fixing the defects; diagrams act from above, the strip being horizontal; the field `ℂ` and the weight `β` of the source are any commutative ring `k` and `δ` in it; `n = 0` is allowed. -/
noncomputable def linkModule (n : ℕ) : ModuleCat.{u} (TL k δ n) :=
  @ModuleCat.of (TL k δ n) _ (LinkState n →₀ k) _
    (Module.compHom (LinkState n →₀ k) (linkRep k δ n).toRingHom)

/-- A combination of link states, as an element of the link module. -/
def linkModule.of {n : ℕ} (v : LinkState n →₀ k) : linkModule k δ n :=
  v

end TemperleyLiebB
