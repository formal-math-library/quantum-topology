/-
The evaluation of a swept picture in modules as a sum over the legs at the crossings.
-/
import Canon.Bridge.Proofs.Hennings.SweepValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationCalculus
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ModuleEvaluation
import Canon.Trisection.Proofs.Evaluation.Frames

/-!
# The value in modules of the sweep of a picture

Let the balanced element be `1`.  The evaluation of the word of a sweep of all events, its curves
coloured by modules, is the sum over the legs at the crossings of the products over the curves of
the traces of the products of their beads, later ones to the left: at a crossing the upper strand
has the first leg, the lower one the second, and the antipode acts on a strand that points down.

## Main definitions

* `HandleCalculus.moduleBead`: the bead of an event.

## Main results

* `HandleCalculus.evalPath_sweep`: the sum over the indices on the edges.
* `HandleCalculus.evalPath_sweep_closed`: the sum of the products of traces.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct
open Function Finset

namespace HandleCalculus

open Canon Canon.SlicedTangle Canon.BeadCalculus Canon.BeadCalculus.Sweep Canon.FinDimModule

universe u v

variable {n : ℕ} {N : Fin n → ℕ}

/-- The event before an event on its curve, which is also the edge that ends there. -/
def precEv (p : Ev N) : Ev N := ⟨p.1, (finRotate _).symm p.2⟩

theorem succEv_precEv (p : Ev N) : succEv (precEv p) = p :=
  congrArg (Sigma.mk p.1) (Equiv.apply_symm_apply _ _)

theorem precEv_succEv (p : Ev N) : precEv (succEv p) = p :=
  congrArg (Sigma.mk p.1) (Equiv.symm_apply_apply _ _)

/-- An edge at an event has it as its upper or as its lower event. -/
theorem upper_or_lower_eq {C : Type} (P : Picture N C) {e p : Ev N}
    (h : e = p ∨ e = precEv p) : P.upper e = p ∨ P.lower e = p := by
  cases hu : P.up e <;> rcases h with rfl | rfl <;>
    simp [Picture.upper, Picture.lower, hu, succEv_precEv]

/-- A name for every edge. -/
def edgeName (e : Ev N) : ℕ := (Fintype.equivFin (Ev N) e).val

/-- A sum over indices on a set of edges with one more edge. -/
theorem sum_piFinset_insert {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (b₀ : β) {S : Finset α} {a : α} (ha : a ∉ S) {M : Type*} [AddCommMonoid M]
    (G : (α → β) → M) :
    ∑ g ∈ Fintype.piFinset (fun e => if e ∈ insert a S then Finset.univ else {b₀}), G g =
      ∑ g ∈ Fintype.piFinset (fun e => if e ∈ S then Finset.univ else {b₀}),
        ∑ j, G (update g a j) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun g => (update g a b₀, g a)) (fun p => update p.1 a p.2)
    ?_ ?_ (fun g _ => by simp) ?_ fun g _ => by simp
  · intro g hg
    simp only [mem_product, Fintype.mem_piFinset, mem_univ, and_true] at hg ⊢
    intro e
    rcases eq_or_ne e a with rfl | he
    · simp [ha]
    · simpa [he] using hg e
  · intro p hp
    simp only [mem_product, Fintype.mem_piFinset, mem_univ, and_true] at hp ⊢
    intro e
    rcases eq_or_ne e a with rfl | he
    · simp
    · simpa [he] using hp e
  · intro p hp
    simp only [mem_product, Fintype.mem_piFinset, mem_univ, and_true] at hp
    refine Prod.ext ?_ (by simp)
    have h := hp a
    rw [if_neg ha, mem_singleton] at h
    simp [← h]

variable {C : Type} {P : Picture N C} {k : Type u} [Field k] {H : Type v} [Ring H]
  [HopfAlgebra k H]

/-- The bead of an event for chosen legs: the first leg on the upper strand, the second on the
lower, the antipode acting on strands that point down. -/
def moduleBead (P : Picture N C) (f : C → H × H) (p : Ev N) : H :=
  match P.kind p with
  | some (c, o) => if P.up p then (if o then (f c).1 else (f c).2)
      else HopfAlgebra.antipode k (if o then (f c).1 else (f c).2)
  | none => 1

variable {X : Fin n → FinDimModule k H} {ι : Type} [Fintype ι] (F : ∀ i, Frame k (X i) ι)

/-- The vectors and functionals of the indices on the edges, at the names of the edges. -/
def edgePairs (idx : Ev N → ι) : ℕ → ∀ c, X c × Module.Dual k (X c) := fun z c =>
  if h : z < Fintype.card (Ev N) then
    ((F c).vec (idx ((Fintype.equivFin (Ev N)).symm ⟨z, h⟩)),
      (F c).cov (idx ((Fintype.equivFin (Ev N)).symm ⟨z, h⟩)))
  else 0

/-- The vectors and functionals at the name of an edge. -/
theorem edgePairs_edgeName (idx : Ev N → ι) (e : Ev N) (c : Fin n) :
    edgePairs F idx (edgeName e) c = ((F c).vec (idx e), (F c).cov (idx e)) :=
  (dif_pos (Fintype.equivFin (Ev N) e).isLt).trans (by simp [edgeName])

/-- The entry of the bead of an event between the indices of the edges at it. -/
def eventEntry (g : Ev N → H) (idx : Ev N → ι) (p : Ev N) : k :=
  (F p.1).entry ((X p.1).action (g p)) (idx p) (idx (precEv p))

/-- The action on the vector or functional of an index is resolved by the frame. -/
theorem endVector_pairAct (a : TangleEnd (Fin n)) (h : H) (i : ι) :
    endVector a (pairAct h ((F a.1).vec i, (F a.1).cov i)) =
      ∑ j, (if a.2 then (F a.1).entry ((X a.1).action h) j i
        else (F a.1).entry ((X a.1).action (HopfAlgebra.antipode k h)) i j) •
          endVector a ((F a.1).vec j, (F a.1).cov j) := by
  obtain ⟨c, _ | _⟩ := a
  · exact ((F c).sum_apply_smul_cov
      ((F c).cov i ∘ₗ (X c).action (HopfAlgebra.antipode k h))).symm
  · exact ((F c).sum_cov_smul_vec ((X c).action h ((F c).vec i))).symm

/-- Two sums in a triple pure tensor come out. -/
theorem sum_smul_tmul_sum_smul_tmul {κ : Type*} [Fintype κ] {U V W : Type*} [AddCommGroup U]
    [Module k U] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] (c d : κ → k)
    (x : κ → U) (y : κ → V) (r : W) :
    (∑ l, d l • y l) ⊗ₜ[k] ((∑ j, c j • x j) ⊗ₜ[k] r) =
      ∑ j, ∑ l, (c j * d l) • y l ⊗ₜ[k] (x j ⊗ₜ[k] r) := by
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, ← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, smul_smul, Finset.smul_sum]

/-- A basis and its dual are resolved by a frame. -/
theorem sum_basis_eq_sum_entry {V : Type*} [AddCommGroup V] [Module k V] {κ : Type*} [Fintype κ]
    (b : Module.Basis κ k V) (G : Frame k V ι) {M : Type*} [AddCommGroup M] [Module k M]
    (β : V →ₗ[k] Module.Dual k V →ₗ[k] M) :
    ∑ i, β (b i) (b.coord i) = ∑ j, ∑ l, G.entry 1 j l • β (G.vec j) (G.cov l) := by
  conv_lhs =>
    enter [2, i]
    rw [← G.sum_cov_smul_vec (b i), ← G.sum_apply_smul_cov (b.coord i)]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
    smul_smul]
  refine Eq.trans (Finset.sum_congr rfl fun l _ => Finset.sum_comm) ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun l _ => ?_)
  rw [← Finset.sum_smul]
  refine congrArg (· • _) ?_
  show ∑ i, _ = G.cov j (G.vec l)
  conv_rhs => rw [← b.sum_repr (G.vec l), map_sum]
  exact Finset.sum_congr rfl fun i _ => by simp

/-- Transport along equal lines of ends keeps the pure tensors. -/
theorem eqToHom_endsVector {s t : List (TangleEnd (Fin n))} (h : s = t)
    (hh : endsObject X s = endsObject X t) (Q : ℕ → ∀ c, X c × Module.Dual k (X c))
    (M : List ℕ) :
    (eqToHom hh).hom.hom.hom (endsVector Q s M) = endsVector Q t M := by
  subst h
  rfl

/-- Transport along equal lines of ends on double sums of pure tensors. -/
theorem eqToHom_sum_endsVector {κ : Type*} [Fintype κ] {s t : List (TangleEnd (Fin n))}
    (h : s = t) (hh : endsObject X s = endsObject X t) (c : κ → κ → k)
    (Q : κ → κ → ℕ → ∀ c, X c × Module.Dual k (X c)) (M : List ℕ) :
    (eqToHom hh).hom.hom.hom (∑ i, ∑ j, c i j • endsVector (Q i j) s M) =
      ∑ i, ∑ j, c i j • endsVector (Q i j) t M := by
  subst h
  rfl

variable {R : H ⊗[k] H} {v : H} (hv : Canon.IsRibbonElement R v)

/-- The morphism of a word followed by one slice, on a sum of pure tensors. -/
theorem evalPath_snoc_apply {s t u : List (TangleEnd (Fin n))}
    {w : List (Slice (Fin n) (NoCoupon (Fin n)))} (x : Slice (Fin n) (NoCoupon (Fin n)))
    (hw : IsPath s w t) (hx : x.src = t) (hu : x.tgt = u) (hwx : IsPath s (w ++ [x]) u)
    (z : (endsObject X s : FinDimModule k H)) :
    letI := FinDimModule.braidedCategory hv.isUniversalRMatrix
    letI := FinDimModule.rigidCategory hv.isUniversalRMatrix.antipode_bijective
    letI := FinDimModule.ribbonCategory hv
    (evalPath X (noCouponMap _) (w ++ [x]) hwx).hom.hom.hom z =
      (eqToHom (congrArg (endsObject X) hu)).hom.hom.hom ((x.eval X (noCouponMap _)).hom.hom.hom
        ((eqToHom (congrArg (endsObject X) hx.symm)).hom.hom.hom
          ((evalPath X (noCouponMap _) w hw).hom.hom.hom z))) := by
  let := FinDimModule.braidedCategory hv.isUniversalRMatrix
  let := FinDimModule.rigidCategory hv.isUniversalRMatrix.antipode_bijective
  let := FinDimModule.ribbonCategory hv
  rw [evalPath_append X (noCouponMap _) hw (b := [x]) ⟨hx, hu⟩ hwx]
  rfl

variable [Fintype C] [DecidableEq C] (ι₀ : ι)
  {w : List (Slice (Fin n) (NoCoupon (Fin n)))} {L : List (Ev N)} {B : Finset (Ev N)}
  {D : Finset C}

open Classical in
/-- The indices on the edges that start in `B` at their lower ends. -/
def edgeChoices (P : Picture N C) (B : Finset (Ev N)) : Finset (Ev N → ι) :=
  Fintype.piFinset fun e =>
    if e ∈ Finset.univ.filter (fun e => P.lower e ∈ B) then Finset.univ else {ι₀}

omit [Fintype C] [DecidableEq C] in
/-- The entries at events see only the indices on the edges at them. -/
theorem eventEntry_update {g : Ev N → H} {idx : Ev N → ι} {a p : Ev N} {j : ι}
    (ha : P.upper a ≠ p) (ha' : P.lower a ≠ p) :
    eventEntry F g (update idx a j) p = eventEntry F g idx p := by
  have h1 : p ≠ a := fun e => (upper_or_lower_eq P (.inl e.symm)).elim ha ha'
  have h2 : precEv p ≠ a := fun e => (upper_or_lower_eq P (.inr e.symm)).elim ha ha'
  simp [eventEntry, h1, h2]

omit [Fintype C] [DecidableEq C] in
/-- The edge that continues through an event, with its entry there. -/
theorem eventEntry_continue {g : Ev N → H} {idx : Ev N → ι} {a a' : Ev N}
    (hla : P.lower a' = P.upper a) (hua : P.up a' = P.up a) (h : H)
    (hg : g (P.upper a) = if P.up a then h else HopfAlgebra.antipode k h) :
    eventEntry F g idx (P.upper a) =
      (if P.up a then (F a.1).entry ((X a.1).action h) (idx a') (idx a)
        else (F a.1).entry ((X a.1).action (HopfAlgebra.antipode k h)) (idx a) (idx a')) := by
  cases hu : P.up a
  · have hp : P.upper a = a := by simp [Picture.upper, hu]
    have hs : succEv a' = a := by
      simpa [Picture.lower, hua.trans hu, hp] using hla
    rw [hp, hu] at hg
    rw [hp, eventEntry, hg, show precEv a = a' by rw [← hs, precEv_succEv]]
    rfl
  · have hp : P.upper a = succEv a := by simp [Picture.upper, hu]
    have hs : a' = succEv a := by
      simpa [Picture.lower, hua.trans hu, hp] using hla
    rw [hp, hu] at hg
    subst hs
    rw [hp, eventEntry, hg, precEv_succEv]
    rfl

omit [Fintype C] [DecidableEq C] in
/-- The pure tensor of a crossed pair after the legs act, resolved by the frames. -/
theorem endsVector_crossPairs (o : Bool) (a b : TangleEnd (Fin n)) {z z' : ℕ} (hz : z ≠ z')
    (e : H × H) (i i' : ι) {Q₀ : ℕ → ∀ c, X c × Module.Dual k (X c)}
    (h₀ : Q₀ z a.1 = ((F a.1).vec i, (F a.1).cov i))
    (h₁ : Q₀ z' b.1 = ((F b.1).vec i', (F b.1).cov i'))
    (Q : ι → ι → ℕ → ∀ c, X c × Module.Dual k (X c)) {y y' : ℕ}
    (hy : ∀ j l, Q j l y a.1 = ((F a.1).vec j, (F a.1).cov j))
    (hy' : ∀ j l, Q j l y' b.1 = ((F b.1).vec l, (F b.1).cov l)) :
    endsVector (crossPairs o z z' e Q₀) [b, a] [z', z] =
      ∑ j, ∑ l,
        ((if a.2 then (F a.1).entry ((X a.1).action (if o then e.1 else e.2)) j i
            else (F a.1).entry ((X a.1).action
              (HopfAlgebra.antipode k (if o then e.1 else e.2))) i j) *
          (if b.2 then (F b.1).entry ((X b.1).action (if o then e.2 else e.1)) l i'
            else (F b.1).entry ((X b.1).action
              (HopfAlgebra.antipode k (if o then e.2 else e.1))) i' l)) •
          endsVector (Q j l) [b, a] [y', y] := by
  simp only [endsVector, crossPairs, update_self, update_of_ne hz, h₀, h₁, hy, hy',
    endVector_pairAct F]
  exact sum_smul_tmul_sum_smul_tmul _ _ _ _ _

omit [Fintype C] [DecidableEq C] in
/-- The morphism of a crossing on the pure tensor of indices. -/
theorem padEnds_crossing_edgePairs {A T : List (Ev N)} {a b a' b' : Ev N} (o : Bool)
    (hnd : (A ++ a :: b :: T).Nodup) (ha' : a' ∉ A ++ a :: b :: T)
    (hb' : b' ∉ A ++ a :: b :: T) (hne : a' ≠ b') (idx : Ev N → ι) :
    letI := FinDimModule.braidedCategory hv.isUniversalRMatrix
    letI := FinDimModule.rigidCategory hv.isUniversalRMatrix.antipode_bijective
    letI := FinDimModule.ribbonCategory hv
    (padEnds X (A.map P.ty) (T.map P.ty)
        ((Generator.crossing (P.ty a) (P.ty b) o).eval X (noCouponMap _))).hom.hom.hom
      (endsVector (edgePairs F idx) (A.map P.ty ++ ([P.ty a, P.ty b] ++ T.map P.ty))
        (A.map edgeName ++ ([edgeName a, edgeName b] ++ T.map edgeName))) =
    ∑ e ∈ crossingLegs hv o, ∑ j, ∑ l,
      ((if P.up a then (F a.1).entry ((X a.1).action (if o then e.1 else e.2)) j (idx a)
          else (F a.1).entry ((X a.1).action
            (HopfAlgebra.antipode k (if o then e.1 else e.2))) (idx a) j) *
        (if P.up b then (F b.1).entry ((X b.1).action (if o then e.2 else e.1)) l (idx b)
          else (F b.1).entry ((X b.1).action
            (HopfAlgebra.antipode k (if o then e.2 else e.1))) (idx b) l)) •
      endsVector (edgePairs F (update (update idx a' j) b' l))
        (A.map P.ty ++ ([P.ty b, P.ty a] ++ T.map P.ty))
        (A.map edgeName ++ ([edgeName b', edgeName a'] ++ T.map edgeName)) := by
  let := FinDimModule.braidedCategory hv.isUniversalRMatrix
  let := FinDimModule.rigidCategory hv.isUniversalRMatrix.antipode_bijective
  let := FinDimModule.ribbonCategory hv
  classical
  have hinj : Function.Injective (edgeName (N := N)) := fun x y e =>
    (Fintype.equivFin (Ev N)).injective (Fin.ext e)
  simp only [List.nodup_append, List.nodup_cons, List.mem_cons, not_or] at hnd
  have hab : edgeName a ≠ edgeName b := fun e => hnd.2.1.1.1 (hinj e)
  simp only [List.mem_append, List.mem_cons, not_or] at ha' hb'
  simp only [← Finset.sum_product']
  refine padEnds_endsVector (N' := [edgeName b', edgeName a']) _ _ _ (by simp) rfl rfl _ _ _
    ((eval_crossing_endsVector hv (P.ty a) (P.ty b) o hab (edgePairs F idx)).trans ?_) ?_
  · rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [one_smul, Finset.sum_product]
    exact endsVector_crossPairs F o (P.ty a) (P.ty b) hab e (idx a) (idx b)
      (edgePairs_edgeName F idx a _) (edgePairs_edgeName F idx b _)
      (fun j l => edgePairs F (update (update idx a' j) b' l))
      (fun j l => by simp [edgePairs_edgeName, Picture.ty, hne]; rfl)
      (fun j l => by simp [edgePairs_edgeName, Picture.ty]; rfl)
  · intro z _ m hm
    have hkeep : ∀ x ∈ A ++ T, edgePairs F (update (update idx a' z.2.1) b' z.2.2) (edgeName x) =
        edgePairs F idx (edgeName x) := fun x hx => funext fun c => by
      simp only [List.mem_append] at hx
      rw [edgePairs_edgeName, edgePairs_edgeName,
        update_of_ne (fun e : x = b' => by subst e; tauto),
        update_of_ne (fun e : x = a' => by subst e; tauto)]
    rw [← List.map_append] at hm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
    exact hkeep x hx

omit [Fintype C] [DecidableEq C] in
/-- The pure tensor of a basis and its dual at a minimum, resolved by the frames. -/
theorem sum_endsVector_cup {κ : Type*} [Fintype κ] (a : TangleEnd (Fin n))
    (bs : Module.Basis κ k (X a.1)) (Q₀ : κ → ℕ → ∀ c, X c × Module.Dual k (X c)) {z z' : ℕ}
    (h₀ : ∀ i, Q₀ i z a.1 = (bs i, bs.coord i) ∧ Q₀ i z' a.1 = (bs i, bs.coord i))
    (Q : ι → ι → ℕ → ∀ c, X c × Module.Dual k (X c)) {y y' : ℕ}
    (hy : ∀ j l, Q j l (if a.2 then y else y') a.1 = ((F a.1).vec j, (F a.1).cov j) ∧
      Q j l (if a.2 then y' else y) a.1 = ((F a.1).vec l, (F a.1).cov l)) :
    ∑ i, (1 : k) • endsVector (Q₀ i) [a, a.flip] [z, z'] =
      ∑ j, ∑ l, (F a.1).entry 1 j l • endsVector (Q j l) [a, a.flip] [y, y'] := by
  obtain ⟨c, _ | _⟩ := a <;>
    simp only [Bool.false_eq_true, if_false, if_true] at hy <;>
    simp only [endsVector, endVector, TangleEnd.flip,
      (h₀ _).1, (h₀ _).2, (hy _ _).1, (hy _ _).2]
  · exact (Finset.sum_congr rfl fun i _ => one_smul k _).trans
      (sum_basis_eq_sum_entry bs (F c) (LinearMap.mk₂ k (fun v φ => φ ⊗ₜ[k] (v ⊗ₜ[k] (1 : k)))
      (fun v v' φ => by simp [TensorProduct.add_tmul, TensorProduct.tmul_add])
      (fun r v φ => by simp [← TensorProduct.smul_tmul'])
      (fun v φ φ' => by simp [TensorProduct.add_tmul])
      (fun r v φ => by simp [← TensorProduct.smul_tmul'])))
  · exact (Finset.sum_congr rfl fun i _ => one_smul k _).trans
      (sum_basis_eq_sum_entry bs (F c) (LinearMap.mk₂ k (fun v φ => v ⊗ₜ[k] (φ ⊗ₜ[k] (1 : k)))
      (fun v v' φ => by simp [TensorProduct.add_tmul])
      (fun r v φ => by simp [← TensorProduct.smul_tmul'])
      (fun v φ φ' => by simp [TensorProduct.add_tmul, TensorProduct.tmul_add])
      (fun r v φ => by simp [← TensorProduct.smul_tmul'])))

omit [Fintype C] [DecidableEq C] in
/-- The morphism of a minimum on the pure tensor of indices. -/
theorem padEnds_cup_edgePairs (hb : balancedElement hv = 1) {A T : List (Ev N)} {a b : Ev N}
    (ha' : a ∉ A ++ T) (hb' : b ∉ A ++ T) (hne : a ≠ b) (hfst : b.1 = a.1) (idx : Ev N → ι) :
    letI := FinDimModule.braidedCategory hv.isUniversalRMatrix
    letI := FinDimModule.rigidCategory hv.isUniversalRMatrix.antipode_bijective
    letI := FinDimModule.ribbonCategory hv
    (padEnds X (A.map P.ty) (T.map P.ty)
        ((Generator.cup (P.ty a)).eval X (noCouponMap _))).hom.hom.hom
      (endsVector (edgePairs F idx) (A.map P.ty ++ ([] ++ T.map P.ty))
        (A.map edgeName ++ ([] ++ T.map edgeName))) =
    ∑ j, ∑ l, (F a.1).entry 1 j l •
      endsVector (edgePairs F (if P.up a then update (update idx a j) b l
          else update (update idx a l) b j))
        (A.map P.ty ++ ([P.ty a, (P.ty a).flip] ++ T.map P.ty))
        (A.map edgeName ++ ([edgeName a, edgeName b] ++ T.map edgeName)) := by
  let := FinDimModule.braidedCategory hv.isUniversalRMatrix
  let := FinDimModule.rigidCategory hv.isUniversalRMatrix.antipode_bijective
  let := FinDimModule.ribbonCategory hv
  classical
  have hinj : Function.Injective (edgeName (N := N)) := fun x y e =>
    (Fintype.equivFin (Ev N)).injective (Fin.ext e)
  have hab : edgeName a ≠ edgeName b := fun e => hne (hinj e)
  simp only [List.mem_append, not_or] at ha' hb'
  simp only [← Finset.sum_product']
  refine padEnds_endsVector (N' := [edgeName a, edgeName b]) _ _ _ (by simp) rfl rfl _ _ _
    ((eval_cup_endsVector hv (P.ty a) (edgePairs F idx) (p := edgeName a)
      (q := edgeName b)).trans ?_) ?_
  · rw [Finset.sum_product]
    refine sum_endsVector_cup F (P.ty a) (Module.Basis.ofVectorSpace k (X a.1)) _ (fun i => ?_)
      (fun j l => edgePairs F (if P.up a then update (update idx a j) b l
        else update (update idx a l) b j)) fun j l => ?_
    · have hc : capValue hv (!P.up a) = 1 := by cases P.up a <;> simp [capValue, hb]
      have h1 : (X a.1).action (capValue hv (!P.up a)) = 1 := by rw [hc, map_one]
      simp only [Picture.ty, update_self, update_of_ne hab]
      exact ⟨(update_self ..).trans (Prod.ext (LinearMap.congr_fun h1 _) rfl),
        (update_self ..).trans (Prod.ext (LinearMap.congr_fun h1 _) rfl)⟩
    · cases hu : P.up a <;> simp [Picture.ty, hu, edgePairs_edgeName, hne] <;> exact ⟨rfl, rfl⟩
  · intro z _ m hm
    rw [← List.map_append] at hm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
    funext c
    simp only [List.mem_append] at hx
    have h1 : x ≠ a := fun e => by subst e; tauto
    have h2 : x ≠ b := fun e => by subst e; tauto
    split <;> simp [edgePairs_edgeName, h1, h2]

omit [Fintype C] [DecidableEq C] in
/-- The morphism of a maximum on the pure tensor of indices. -/
theorem padEnds_cap_edgePairs (hb : balancedElement hv = 1) {A T : List (Ev N)} {a b : Ev N}
    (idx : Ev N → ι) :
    letI := FinDimModule.braidedCategory hv.isUniversalRMatrix
    letI := FinDimModule.rigidCategory hv.isUniversalRMatrix.antipode_bijective
    letI := FinDimModule.ribbonCategory hv
    (padEnds X (A.map P.ty) (T.map P.ty)
        ((Generator.cap (P.ty a)).eval X (noCouponMap _))).hom.hom.hom
      (endsVector (edgePairs F idx) (A.map P.ty ++ ([P.ty a, (P.ty a).flip] ++ T.map P.ty))
        (A.map edgeName ++ ([edgeName a, edgeName b] ++ T.map edgeName))) =
    (F a.1).entry 1 (idx (if P.up a then b else a)) (idx (if P.up a then a else b)) •
      endsVector (edgePairs F idx) (A.map P.ty ++ ([] ++ T.map P.ty))
        (A.map edgeName ++ ([] ++ T.map edgeName)) := by
  let := FinDimModule.braidedCategory hv.isUniversalRMatrix
  let := FinDimModule.rigidCategory hv.isUniversalRMatrix.antipode_bijective
  let := FinDimModule.ribbonCategory hv
  refine (padEnds_endsVector (ι := Unit) (N' := []) _ _ _ (by simp) rfl rfl {()}
    (fun _ => (F a.1).entry 1 (idx (if P.up a then b else a)) (idx (if P.up a then a else b)))
    (fun _ => edgePairs F idx) ((eval_cap_endsVector hv (P.ty a) (edgeName a) (edgeName b)
      (edgePairs F idx)).trans ?_) fun _ _ _ _ => rfl).trans (sum_singleton ..)
  rw [sum_singleton]
  refine congrArg (· • _) ?_
  cases hua : P.up a <;>
    simp [Picture.ty, hua, edgePairs_edgeName, Frame.entry, cupValue, hb] <;>
    exact congrArg _ (LinearMap.congr_fun (map_one (X a.1).action) _)

omit [Fintype C] [DecidableEq C] in
/-- The edges that start in `B` at their lower ends. -/
theorem edgeChoices_congr [DecidableEq (Ev N)] {B : Finset (Ev N)} (S : Finset (Ev N))
    (hS : ∀ e, P.lower e ∈ B ↔ e ∈ S) :
    edgeChoices ι₀ P B = Fintype.piFinset fun e => if e ∈ S then Finset.univ else {ι₀} := by
  classical
  ext g
  simp only [edgeChoices, Fintype.mem_piFinset, mem_filter, mem_univ, true_and]
  exact forall_congr' fun e => by by_cases h : e ∈ S <;> simp [h, hS e]

include hv in
/-- The evaluation of the word of a sweep: the sum over the legs and over the indices on the
edges below the line of the products of the entries at the swept events times the pure tensors of
the indices on the line. -/
theorem evalPath_sweep (hb : balancedElement hv = 1) (h : Steps P w L B D)
    (Q : ℕ → ∀ c, X c × Module.Dual k (X c)) :
    letI := FinDimModule.braidedCategory hv.isUniversalRMatrix
    letI := FinDimModule.rigidCategory hv.isUniversalRMatrix.antipode_bijective
    letI := FinDimModule.ribbonCategory hv
    (evalPath X (noCouponMap _) w h.isPath).hom.hom.hom (endsVector Q [] []) =
      ∑ f ∈ choices hv P D, ∑ idx ∈ edgeChoices ι₀ P B,
        (∏ p ∈ B, eventEntry F (moduleBead (k := k) P f) idx p) •
          endsVector (edgePairs F idx) (L.map P.ty) (L.map edgeName) := by
  let := FinDimModule.braidedCategory hv.isUniversalRMatrix
  let := FinDimModule.rigidCategory hv.isUniversalRMatrix.antipode_bijective
  let := FinDimModule.ribbonCategory hv
  classical
  induction h with
  | nil =>
    have hc : choices hv P (∅ : Finset C) = {fun _ => (0, 0)} := by
      ext f
      simp [mem_choices, funext_iff]
    have he : edgeChoices ι₀ P (∅ : Finset (Ev N)) = {fun _ => ι₀} := by
      ext f
      simp [edgeChoices, funext_iff]
    rw [hc, he, sum_singleton, sum_singleton, prod_empty, one_smul]
    rfl
  | @cross w A T B D a b a' b' c h hpB hqB hpq hc hka hkb hla hlb hua hub hA hB ih =>
    obtain ⟨hnd, hiff⟩ := h.nodup_and_mem_line_iff
    have ha' : a' ∉ A ++ a :: b :: T := fun hm => hpB (hla ▸ ((hiff a').1 hm).1)
    have hb' : b' ∉ A ++ a :: b :: T := fun hm => hqB (hlb ▸ ((hiff b').1 hm).1)
    have hab' : a' ≠ b' := fun e => hpq (by rw [← hla, ← hlb, e])
    have la := (hiff a).1 (by simp)
    have lb := (hiff b).1 (by simp)
    have upa : P.up (P.upper a) = P.up a := Picture.up_upper hla hua
    have upb : P.up (P.upper b) = P.up b := Picture.up_upper hlb hub
    set S := Finset.univ.filter fun e => P.lower e ∈ B with hS
    set B' := insert (P.upper a) (insert (P.upper b) B)
    have ha'S : a' ∉ S := by simp [hS, hla, hpB]
    have hb'S : b' ∉ insert a' S := by simp [hS, hlb, hqB, hab'.symm]
    have hS' : ∀ e, P.lower e ∈ B' ↔ e ∈ insert b' (insert a' S) := by
      intro e
      simp only [B', hS, mem_insert, mem_filter, mem_univ, true_and]
      constructor
      · rintro (he | he | he)
        · exact .inr (.inl (Picture.eq_of_lower_eq_upper hla
            (fun e' => hpB (e' ▸ la.1)) he))
        · exact .inl (Picture.eq_of_lower_eq_upper hlb (fun e' => hqB (e' ▸ lb.1)) he)
        · exact .inr (.inr he)
      · rintro (rfl | rfl | he)
        exacts [.inr (.inl hlb), .inl hla, .inr (.inr he)]
    have htgt : (A.map P.ty ++ ([P.ty b, P.ty a] ++ T.map P.ty)) =
        (A ++ b' :: a' :: T).map P.ty := by
      have ea := congrArg Sigma.fst hla
      have eb := congrArg Sigma.fst hlb
      rw [Picture.lower_fst, Picture.upper_fst] at ea eb
      simp [Picture.ty, hua, hub, ea, eb]
    have hB'fst : ∀ {x : Ev N}, (P.upper x).1 = x.1 := fun {x} => P.upper_fst x
    set x : Slice (Fin n) (NoCoupon (Fin n)) :=
      ⟨A.map P.ty, .crossing (P.ty a) (P.ty b) (P.leftOver c), T.map P.ty⟩
    rw [evalPath_snoc_apply hv x h.isPath (by simp [x, Slice.src, Generator.src]) htgt, ih]
    simp only [map_sum, map_smul, eqToHom_endsVector (h := (by simp [Slice.src, Generator.src] :
      (A ++ a :: b :: T).map P.ty =
        (⟨A.map P.ty, .crossing (P.ty a) (P.ty b) (P.leftOver c), T.map P.ty⟩ :
          Slice (Fin n) (NoCoupon (Fin n))).src))]
    rw [sum_choices_insert hv hc, edgeChoices_congr ι₀ (B := B') _ hS']
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [Finset.sum_comm (s := crossingLegs hv (P.leftOver c))]
    rw [sum_piFinset_insert ι₀ hb'S, sum_piFinset_insert ι₀ ha'S]
    refine Finset.sum_congr rfl fun idx hidx => ?_
    rw [show (A ++ a :: b :: T).map edgeName =
      A.map edgeName ++ ([edgeName a, edgeName b] ++ T.map edgeName) by simp]
    refine (congrArg ((∏ p ∈ B, eventEntry F (moduleBead (k := k) P f) idx p) • ·)
      ((congrArg _ (padEnds_crossing_edgePairs F hv (P := P) (P.leftOver c) hnd ha' hb' hab'
        idx)).trans (map_sum _ _ _))).trans ?_
    rw [Finset.smul_sum]
    refine Eq.trans ?_ (Finset.sum_congr rfl fun j _ => Finset.sum_comm)
    refine Eq.trans ?_ Finset.sum_comm
    refine Finset.sum_congr rfl fun e _ => (congrArg (_ • ·) (eqToHom_sum_endsVector htgt _ _
      (fun j l => edgePairs F (update (update idx a' j) b' l)) _)).trans ?_
    simp only [Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    refine congrArg₂ (· • ·) ?_ (congrArg _ (by simp))
    rw [Finset.prod_insert (by simp [hpB, hpq]), Finset.prod_insert hqB]
    set idx' := update (update idx a' j) b' l
    have hga : moduleBead (k := k) P (update f c e) (P.upper a) =
        if P.up a then (if P.leftOver c then e.1 else e.2)
          else HopfAlgebra.antipode k (if P.leftOver c then e.1 else e.2) := by
      simp [moduleBead, hka, upa]
    have hgb : moduleBead (k := k) P (update f c e) (P.upper b) =
        if P.up b then (if P.leftOver c then e.2 else e.1)
          else HopfAlgebra.antipode k (if P.leftOver c then e.2 else e.1) := by
      cases ho : P.leftOver c <;> simp [moduleBead, hkb, upb, ho]
    have hna : a ≠ a' ∧ a ≠ b' ∧ b ≠ a' ∧ b ≠ b' := by
      simp only [List.mem_append, List.mem_cons, not_or] at ha' hb'
      exact ⟨fun h => ha'.2.1 h.symm, fun h => hb'.2.1 h.symm, fun h => ha'.2.2.1 h.symm,
        fun h => hb'.2.2.1 h.symm⟩
    have hBkeep : ∀ p ∈ B, eventEntry F (moduleBead (k := k) P (update f c e)) idx' p =
        eventEntry F (moduleBead (k := k) P f) idx p := by
      intro p hp
      simp only [mem_insert, not_or, B'] at hA hB
      rw [eventEntry_update (P := P) F (fun e' : P.upper b' = p => hB.2.2 (e' ▸ hp))
          (fun e' => hqB (hlb ▸ e' ▸ hp)),
        eventEntry_update (P := P) F (fun e' : P.upper a' = p => hA.2.2 (e' ▸ hp))
          (fun e' => hpB (hla ▸ e' ▸ hp))]
      refine congrArg (fun g => (F p.1).entry ((X p.1).action g) (idx p) (idx (precEv p))) ?_
      simp only [moduleBead]
      cases hk : P.kind p with
      | none => rfl
      | some co =>
        have : co.1 ≠ c := fun e' => hc (h.mem_of_kind hp (hk.trans (by rw [← e'])))
        simp [Function.update_of_ne this]
    rw [Finset.prod_congr rfl hBkeep, eventEntry_continue F hla hua _ hga,
      eventEntry_continue F hlb hub _ hgb]
    simp only [idx', update_self, update_of_ne hab', update_of_ne hna.1, update_of_ne hna.2.1,
      update_of_ne hna.2.2.1, update_of_ne hna.2.2.2]
    ring
  | @cup w A T B D a b h hpB hb' hu hk htu hA hB ih =>
    obtain ⟨hnd, hiff⟩ := h.nodup_and_mem_line_iff
    have haL : a ∉ A ++ T := fun hm => hpB ((hiff a).1 hm).1
    have hbL : b ∉ A ++ T := fun hm => hpB (hb' ▸ ((hiff b).1 hm).1)
    have hab : a ≠ b := fun e => by rw [e] at hu; cases hq : P.up b <;> simp [hq] at hu
    have hfst : b.1 = a.1 := by rw [← P.lower_fst b, hb', P.lower_fst]
    set S := Finset.univ.filter fun e => P.lower e ∈ B with hS
    have haS : a ∉ S := by simp [hS, hpB]
    have hbS : b ∉ insert a S := by simp [hS, hb', hpB, hab.symm]
    have hS' : ∀ e, P.lower e ∈ insert (P.lower a) B ↔ e ∈ insert b (insert a S) := by
      intro e
      simp only [hS, mem_insert, mem_filter, mem_univ, true_and]
      constructor
      · rintro (he | he)
        · rcases Picture.eq_or_eq_of_ends hab (.inr he) (.inr rfl) (.inr hb') with rfl | rfl
          exacts [.inr (.inl rfl), .inl rfl]
        · exact .inr (.inr he)
      · rintro (rfl | rfl | he)
        exacts [.inl hb', .inl rfl, .inr he]
    have htgt : (A.map P.ty ++ ([P.ty a, (P.ty a).flip] ++ T.map P.ty)) =
        (A ++ a :: b :: T).map P.ty := by
      simp [Picture.ty, TangleEnd.flip, hu, hfst]
    set x : Slice (Fin n) (NoCoupon (Fin n)) := ⟨A.map P.ty, .cup (P.ty a), T.map P.ty⟩
    rw [evalPath_snoc_apply hv x h.isPath (by simp [x, Slice.src, Generator.src]) htgt, ih]
    simp only [map_sum, map_smul, eqToHom_endsVector (h := (by simp [Slice.src, Generator.src] :
      (A ++ T).map P.ty =
        (⟨A.map P.ty, .cup (P.ty a), T.map P.ty⟩ : Slice (Fin n) (NoCoupon (Fin n))).src))]
    rw [edgeChoices_congr ι₀ (B := insert (P.lower a) B) _ hS']
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [sum_piFinset_insert ι₀ hbS, sum_piFinset_insert ι₀ haS]
    refine Finset.sum_congr rfl fun idx hidx => ?_
    rw [show (A ++ T).map edgeName = A.map edgeName ++ ([] ++ T.map edgeName) by simp]
    refine (congrArg ((∏ p ∈ B, eventEntry F (moduleBead (k := k) P f) idx p) • ·)
      ((congrArg _ (padEnds_cup_edgePairs F hv (P := P) hb haL hbL hab hfst idx)).trans
        (eqToHom_sum_endsVector htgt _ _ (fun j l => edgePairs F (if P.up a then
          update (update idx a j) b l else update (update idx a l) b j)) _))).trans ?_
    simp only [Finset.smul_sum, smul_smul]
    have hBkeep : ∀ j l, ∀ p ∈ B,
        eventEntry F (moduleBead (k := k) P f) (update (update idx a j) b l) p =
          eventEntry F (moduleBead (k := k) P f) idx p := by
      intro j l p hp
      simp only [mem_insert, not_or] at hA hB
      rw [eventEntry_update (P := P) F (fun e' : P.upper b = p => hB.2 (e' ▸ hp))
          (fun e' => hpB (hb' ▸ e' ▸ hp)),
        eventEntry_update (P := P) F (fun e' : P.upper a = p => hA.2 (e' ▸ hp))
          (fun e' => hpB (e' ▸ hp))]
    have hg : moduleBead (k := k) P f (P.lower a) = 1 := by simp [moduleBead, hk]
    cases hua : P.up a
    · refine Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun l _ => ?_)
      simp only [Bool.false_eq_true, if_false]
      refine congrArg₂ (· • ·) ?_ (congrArg _ (by simp))
      have hub : P.up b = true := by rw [hu, hua]; rfl
      have hp : P.lower a = b := by rw [← hb']; simp [Picture.lower, hub]
      have hs : succEv a = b := by simpa [Picture.lower, hua] using hp
      rw [Finset.prod_insert hpB, Finset.prod_congr rfl (hBkeep j l), mul_comm]
      refine congrArg (· * _) ?_
      rw [eventEntry, hg, hp, map_one, show precEv b = a by rw [← hs, precEv_succEv]]
      rw [update_self, update_of_ne hab, update_self]
      obtain ⟨a₁, a₂⟩ := a
      obtain ⟨b₁, b₂⟩ := b
      obtain rfl : b₁ = a₁ := hfst
      rfl
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
      simp only [if_true]
      refine congrArg₂ (· • ·) ?_ (congrArg _ (by simp))
      have hp : P.lower a = a := by simp [Picture.lower, hua]
      have hub : P.up b = false := by rw [hu, hua]; rfl
      have hs : succEv b = a := by simpa [Picture.lower, hub, hua] using hb'
      rw [Finset.prod_insert hpB, Finset.prod_congr rfl (hBkeep j l), mul_comm]
      refine congrArg (· * _) ?_
      rw [eventEntry, hg, hp, map_one, show precEv a = b by rw [← hs, precEv_succEv]]
      rw [update_self, update_of_ne hab, update_self]
  | @cap w A T B D a b h hpB hb' hu hk htu ih =>
    obtain ⟨hnd, hiff⟩ := h.nodup_and_mem_line_iff
    have hab : a ≠ b := fun e => by rw [e] at hu; cases hq : P.up b <;> simp [hq] at hu
    have hfst : b.1 = a.1 := by rw [← P.upper_fst b, hb', P.upper_fst]
    have la := (hiff a).1 (by simp)
    have lb := (hiff b).1 (by simp)
    have hS' : ∀ e, P.lower e ∈ insert (P.upper a) B ↔
        e ∈ Finset.univ.filter fun e => P.lower e ∈ B := by
      intro e
      simp only [mem_insert, mem_filter, mem_univ, true_and]
      refine ⟨fun he => he.resolve_left fun he => ?_, .inr⟩
      rcases Picture.eq_or_eq_of_ends hab (.inr he) (.inl rfl) (.inl hb') with rfl | rfl
      exacts [la.2 (he ▸ la.1), hpB (he ▸ lb.1)]
    have hsrc : (A ++ a :: b :: T).map P.ty =
        A.map P.ty ++ ([P.ty a, (P.ty a).flip] ++ T.map P.ty) := by
      simp [Picture.ty, TangleEnd.flip, hu, hfst]
    have htgt : A.map P.ty ++ ([] ++ T.map P.ty) = (A ++ T).map P.ty := by simp
    set x : Slice (Fin n) (NoCoupon (Fin n)) := ⟨A.map P.ty, .cap (P.ty a), T.map P.ty⟩
    rw [evalPath_snoc_apply hv x h.isPath hsrc.symm htgt, ih]
    have hx : (A ++ a :: b :: T).map P.ty =
        (⟨A.map P.ty, .cap (P.ty a), T.map P.ty⟩ : Slice (Fin n) (NoCoupon (Fin n))).src := by
      rw [hsrc]
      simp [Slice.src, Generator.src]
    simp only [map_sum, map_smul, eqToHom_endsVector (h := hx)]
    rw [edgeChoices_congr ι₀ (B := insert (P.upper a) B) _ hS']
    refine Finset.sum_congr rfl fun f hf => Finset.sum_congr rfl fun idx hidx => ?_
    rw [show (A ++ a :: b :: T).map edgeName =
      A.map edgeName ++ ([edgeName a, edgeName b] ++ T.map edgeName) by simp]
    refine (congrArg ((∏ p ∈ B, eventEntry F (moduleBead (k := k) P f) idx p) • ·)
      ((congrArg _ (padEnds_cap_edgePairs F hv (P := P) hb idx)).trans
        ((map_smul _ _ _).trans (congrArg (_ • ·) (eqToHom_endsVector htgt _ _ _))))).trans ?_
    rw [smul_smul, Finset.prod_insert hpB, mul_comm]
    refine congrArg₂ (· • ·) (congrArg (· * _) ?_) (congrArg _ (by simp))
    have hg : moduleBead (k := k) P f (P.upper a) = 1 := by simp [moduleBead, hk]
    cases hua : P.up a
    · have hp : P.upper a = a := by simp [Picture.upper, hua]
      have hub : P.up b = true := by rw [hu, hua]; rfl
      have hs : succEv b = a := by
        simpa [Picture.upper, hub, hua] using hb'
      rw [eventEntry, hg, hp, map_one, show precEv a = b by rw [← hs, precEv_succEv]]
      simp
    · have hub : P.up b = false := by rw [hu, hua]; rfl
      have hp : P.upper a = b := by rw [← hb']; simp [Picture.upper, hub]
      have hs : succEv a = b := by simpa [Picture.upper, hua] using hp
      rw [eventEntry, hg, hp, map_one, show precEv b = a by rw [← hs, precEv_succEv]]
      simp only [if_true]
      obtain ⟨a₁, a₂⟩ := a
      obtain ⟨b₁, b₂⟩ := b
      obtain rfl : b₁ = a₁ := hfst
      rfl

omit [Fintype C] [DecidableEq C] in
/-- Summed over all indices on the edges, the products of the entries at the events are the
products over the curves of the traces of the products of their chains. -/
theorem sum_prod_eventEntry (g : Ev N → H) (hN : ∀ i, 0 < N i) :
    ∑ idx : Ev N → ι, ∏ p, eventEntry F g idx p =
      ∏ i, LinearMap.trace k (X i)
        (List.ofFn fun q => (X i).action (g ⟨i, Fin.rev q⟩)).prod := by
  classical
  have hi : ∀ i, LinearMap.trace k (X i)
      (List.ofFn fun q => (X i).action (g ⟨i, Fin.rev q⟩)).prod =
        ∑ a : Fin (N i) → ι, ∏ q, (F i).entry ((X i).action (g ⟨i, q⟩)) (a q)
          (a ((finRotate (N i)).symm q)) := fun i =>
    ((F i).sum_cycle (hN i) fun q => (X i).action (g ⟨i, q⟩)).symm
  rw [Finset.prod_congr rfl fun i _ => hi i, Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.piCurry fun (i : Fin n) (_ : Fin (N i)) => ι) _ _ fun idx => ?_
  rw [Fintype.prod_sigma]
  rfl

omit [Fintype ι] in
include hv in
/-- The evaluation of the word of a sweep of all events: the sum over the legs at the crossings of
the products over the curves of the traces of the products of their beads, later ones to the
left. -/
theorem evalPath_sweep_closed (hb : balancedElement hv = 1) (hN : ∀ i, 0 < N i)
    (h : Steps P w [] univ univ) :
    letI := FinDimModule.braidedCategory hv.isUniversalRMatrix
    letI := FinDimModule.rigidCategory hv.isUniversalRMatrix.antipode_bijective
    letI := FinDimModule.ribbonCategory hv
    (evalPath X (noCouponMap _) w h.isPath).hom.hom.hom (1 : k) =
      ∑ f ∈ Fintype.piFinset (fun c => crossingLegs hv (P.leftOver c)),
        ∏ i, LinearMap.trace k (X i)
          (List.ofFn fun q => (X i).action (moduleBead (k := k) P f ⟨i, Fin.rev q⟩)).prod := by
  classical
  obtain ⟨F⟩ : Nonempty (∀ i, Frame k (X i) (Fin (∑ j, Module.finrank k (X j) + 1))) :=
    Classical.nonempty_pi.2 fun i => nonempty_frame
      (Nat.le_succ_of_le (Finset.single_le_sum (f := fun j => Module.finrank k (X j))
        (fun _ _ => Nat.zero_le _) (mem_univ i)))
  have hf : choices hv P univ = Fintype.piFinset (fun c => crossingLegs hv (P.leftOver c)) := by
    ext f
    simp [mem_choices]
  have he : edgeChoices (0 : Fin (∑ j, Module.finrank k (X j) + 1)) P (univ : Finset (Ev N)) =
      univ := by
    ext g
    simp [edgeChoices]
  have h1 := evalPath_sweep F hv 0 hb h fun _ _ => 0
  rw [hf, he] at h1
  refine h1.trans (Finset.sum_congr rfl fun f _ => ?_)
  rw [← sum_prod_eventEntry F (moduleBead (k := k) P f) hN]
  exact Finset.sum_congr rfl fun idx _ => (show (_ : k) * 1 = _ from mul_one _)

end HandleCalculus

end
