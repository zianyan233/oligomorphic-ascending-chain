import Std
/- Local checks for the length-tower construction.  Only additive
   operations needed in the arguments are included in the interface. -/
namespace Tower
structure Space where
  V : Type
  zero : V
  add : V → V → V
  len : V → Nat
  len_zero : len zero = 0
  cancel : ∀ a b, add a b = zero ↔ a = b
  tri : ∀ a b, len (add a b) ≤ len a + len b

structure Inc (A B : Space) where
  f : A.V → B.V
  iso : ∀ a, B.len (f a) = A.len a

structure Step (A B : Space) (r : Nat) where
  p : A.V → B.V
  plus : ∀ x y, p (A.add x y) = B.add (p x) (p y)
  nonexp : ∀ x, B.len (p x) ≤ A.len x
  lift : ∀ y, ∃ x, p x = y ∧ A.len x = B.len y
  gap : ∀ x, p x = B.zero → x ≠ A.zero → r ≤ A.len x

variable {A B C A' B' C' : Space} {r : Nat}

theorem short_unique (q : Step A B r) (x y : A.V)
    (eq : q.p x = q.p y) (h : A.len x + A.len y < r) : x = y := by
  apply (A.cancel x y).mp
  apply Classical.byContradiction
  intro hn
  have e : q.p (A.add x y) = B.zero := by rw [q.plus, B.cancel]; exact eq
  have := q.gap _ e hn
  have := A.tri x y
  omega

theorem tail_isometry (q : Step A B r) (x : A.V)
    (h : 2 * A.len x < r) : B.len (q.p x) = A.len x := by
  obtain ⟨y, hy, ly⟩ := q.lift (q.p x)
  have := q.nonexp x
  have e := short_unique q y x hy (by omega)
  rw [e] at ly
  exact ly.symm

-- Cost of any pair representing a point of the left summand.
theorem side_bound (i : Inc A B) (j : Inc A C) (b : B.V) (a : A.V) :
    B.len (B.add b (i.f a)) ≤ B.len b + C.len (j.f a) := by
  rw [j.iso, ← i.iso]
  exact B.tri _ _

-- A pair projects to zero in the upper amalgam exactly when its
-- projections are the two images of the same a'. Under the cost
-- threshold it must already be a diagonal pair downstairs.
theorem pushout_gap
    (u : Step A A' r) (v : Step B B' r) (w : Step C C' r)
    (i : Inc A B) (j : Inc A C) (i' : Inc A' B') (j' : Inc A' C')
    (si : ∀ a, v.p (i.f a) = i'.f (u.p a))
    (sj : ∀ a, w.p (j.f a) = j'.f (u.p a))
    (b : B.V) (c : C.V) (small : B.len b + C.len c < r)
    (up : ∃ a', v.p b = i'.f a' ∧ w.p c = j'.f a') :
    ∃ a, b = i.f a ∧ c = j.f a := by
  obtain ⟨a', hb, hc⟩ := up
  obtain ⟨a, ha, la⟩ := u.lift a'
  have lb := v.nonexp b
  have lc := w.nonexp c
  rw [hb, i'.iso] at lb
  rw [hc, j'.iso] at lc
  refine ⟨a, short_unique v b (i.f a) ?_ ?_, short_unique w c (j.f a) ?_ ?_⟩
  · rw [si, ha, hb]
  · rw [i.iso]; omega
  · rw [sj, ha, hc]
  · rw [j.iso]; omega

theorem lift_pair (v : Step B B' r) (w : Step C C' r) (b' : B'.V) (c' : C'.V) :
    ∃ b c, v.p b = b' ∧ w.p c = c' ∧ B.len b + C.len c = B'.len b' + C'.len c' := by
  obtain ⟨b,hb,lb⟩ := v.lift b'
  obtain ⟨c,hc,lc⟩ := w.lift c'
  exact ⟨b,c,hb,hc, by rw [lb,lc]⟩

-- Lists are finite presentations of formal F₂ sums.
variable {X : Type}
def ev (U : Space) (f : X → U.V) : List X → U.V
  | [] => U.zero
  | a :: l => U.add (f a) (ev U f l)

theorem map_ev (q : Step A B r) (f : X → A.V) (l : List X) :
    q.p (ev A f l) = ev B (fun x => q.p (f x)) l := by
  induction l with
  | nil =>
    have e := (A.cancel A.zero A.zero).mpr rfl
    have k := q.plus A.zero A.zero
    rw [e, (B.cancel _ _).mpr rfl] at k
    exact k
  | cons a l ih => simp only [ev, q.plus, ih]

theorem cost (f : X → A.V) (h : ∀ x, A.len (f x) ≤ 1) (l : List X) :
    A.len (ev A f l) ≤ l.length := by
  induction l with
  | nil => exact Nat.le_of_eq A.len_zero
  | cons a l ih =>
    simp only [ev, List.length_cons]
    have := A.tri (f a) (ev A f l)
    have := h a
    omega

theorem strict_step (q : Step A B r) (f : X → A.V)
    (l : List X) (nz : ev A f l ≠ A.zero) (kill : q.p (ev A f l) = B.zero) :
    (∀ t, ev A f t = A.zero → ev B (fun x => q.p (f x)) t = B.zero) ∧
    (∃ t, ev B (fun x => q.p (f x)) t = B.zero ∧ ev A f t ≠ A.zero) := by
  constructor
  · intro t ht
    rw [← map_ev, ht]
    exact map_ev q f []
  · exact ⟨l, (map_ev q f l).symm.trans kill, nz⟩

#print axioms pushout_gap
#print axioms tail_isometry
#print axioms cost
#print axioms strict_step
end Tower

namespace Tower
-- Over F₂ the span is the closure under 0 and addition. act g represents
-- the induced linear permutation. Only identity and composition are needed.
structure Action (M G : Type) (zero : M) (plus : M → M → M) where
  act : G → M → M
  one : G
  mul : G → G → G
  unit : ∀ x, act one x = x
  comp : ∀ g h x, act g (act h x) = act (mul g h) x
  fix : ∀ g, act g zero = zero
  lin : ∀ g x y, act g (plus x y) = plus (act g x) (act g y)

variable {M G : Type} {z : M} {add : M → M → M}
inductive Span (s : Action M G z add) (u : Nat → M) (n : Nat) : M → Prop
  | nil : Span s u n z
  | gen (i : Nat) (lt : i < n) (g : G) : Span s u n (s.act g (u i))
  | sum {x y} : Span s u n x → Span s u n y → Span s u n (add x y)

variable (s : Action M G z add) (u : Nat → M)

theorem stable {n : Nat} (g : G) {x : M} (h : Span s u n x) :
    Span s u n (s.act g x) := by
  induction h with
  | nil => rw [s.fix]; exact .nil
  | gen i lt k => rw [s.comp]; exact .gen i lt _
  | sum _ _ a b => rw [s.lin]; exact .sum a b

theorem mono {n m : Nat} (le : n ≤ m) {x : M} (h : Span s u n x) :
    Span s u m x := by
  induction h with
  | nil => exact .nil
  | gen i lt g => exact .gen i (Nat.lt_of_lt_of_le lt le) g
  | sum _ _ a b => exact .sum a b

theorem strict_orbit_chain (K : Nat → M → Prop)
    (zero : ∀ n, K n z)
    (plus : ∀ n x y, K n x → K n y → K n (add x y))
    (inv : ∀ n g x, K n x → K n (s.act g x))
    (inc : ∀ n x, K n x → K (n+1) x)
    (hit : ∀ n, K (n+1) (u n)) (miss : ∀ n, ¬ K n (u n)) (n : Nat) :
    (∀ x, Span s u n x → Span s u (n+1) x) ∧
    Span s u (n+1) (u n) ∧ ¬ Span s u n (u n) := by
  have climb : ∀ i j, i ≤ j → ∀ x, K i x → K j x := by
    intro i j le x h
    induction le with
    | refl => exact h
    | step _ ih => exact inc _ _ ih
  have bound : ∀ x, Span s u n x → K n x := by
    intro x h
    induction h with
    | nil => exact zero n
    | gen i lt g => exact inv n g _ (climb (i+1) n lt _ (hit i))
    | sum _ _ a b => exact plus _ _ _ a b
  refine ⟨fun _ h => mono s u (Nat.le_succ n) h, ?_, fun h => miss n (bound _ h)⟩
  have h := Span.gen (s := s) (u := u) (n := n+1) n (Nat.lt_succ_self n) s.one
  rw [s.unit] at h
  exact h
#print axioms stable
#print axioms strict_orbit_chain
end Tower

-- Stabilization of zero tests for arbitrary finite lists and invariance
-- under permutations preserving only the bounded-arity level tests.
namespace Tower
structure Levels (X : Type) where
  U : Nat → Space
  p : ∀ i, Step (U i) (U (i+1)) (i+2)
  f : ∀ i, X → (U i).V
  bound : ∀ i a, (U i).len (f i a) ≤ 1
  commute : ∀ i a, (p i).p (f i a) = f (i+1) a

namespace Levels
variable {X : Type} (t : Levels X)
def Z (i : Nat) (l : List X) : Prop := ev (t.U i) (t.f i) l = (t.U i).zero

theorem next (i : Nat) (l : List X) :
    (t.p i).p (ev (t.U i) (t.f i) l) = ev (t.U (i+1)) (t.f (i+1)) l := by
  rw [map_ev, show (fun a => (t.p i).p (t.f i a)) = t.f (i+1) from funext (t.commute i)]

theorem step_iff (i : Nat) (l : List X) (h : l.length ≤ i) :
    t.Z (i+1) l ↔ t.Z i l := by
  unfold Z
  rw [← t.next i l]
  constructor
  · intro hx
    apply Classical.byContradiction
    intro hn
    have := (t.p i).gap _ hx hn
    have := cost (t.f i) (t.bound i) l
    omega
  · intro hx
    rw [hx]
    exact t.next i []

theorem truncate (i : Nat) (l : List X) : t.Z i l ↔ t.Z (min i l.length) l := by
  induction i with
  | zero => simp
  | succ i ih =>
    by_cases h : l.length ≤ i
    · rw [t.step_iff i l h, Nat.min_eq_right (by omega : l.length ≤ i+1)]
      rw [Nat.min_eq_right h] at ih
      exact ih
    · rw [Nat.min_eq_left (by omega : i+1 ≤ l.length)]

theorem invariant (g : X → X)
    (rel : ∀ (l : List X) (i : Nat), i ≤ l.length → (t.Z i l ↔ t.Z i (l.map g)))
    (i : Nat) (l : List X) : t.Z i l ↔ t.Z i (l.map g) := by
  rw [t.truncate i l, t.truncate i (l.map g), List.length_map]
  exact rel l _ (Nat.min_le_right _ _)

#print axioms truncate
#print axioms invariant
end Levels
end Tower
