/-
 The full 10 by 10 lattice. A 19-point set has path deficit exactly 3.
 Insertion at the cheapest site costs only two deletions.

 This file checks the lower bound by a closed set of 22 allowed sites,
 then checks a 17-move legal route at floor 16 to a maximum of size 20.
 All 100 sites remain available. No assumptions on the number of moves.
 The minimality of the square size is a separate computer enumeration.

 Definitions correspond to Kudriashov and Athanor Lab, paper 80 §§2–3.
 The final board is a reflection of entry 123 in n10_iden in the
 configuration collection of Achim Flammenkamp.
-/
import Std
namespace NoThree10
abbrev Pt := Nat × Nat
abbrev Board := List Pt
abbrev Edge := Pt × Pt

def Inside (n : Nat) (p : Pt) : Prop := p.1 < n ∧ p.2 < n

-- Expansion of the zero determinant, with both sides nonnegative.
def OnLine (p a b : Pt) : Prop :=
  p.1 * a.2 + a.1 * b.2 + b.1 * p.2 = p.2 * a.1 + a.2 * b.1 + b.2 * p.1

instance (n : Nat) (p : Pt) : Decidable (Inside n p) := by unfold Inside; infer_instance
instance (p a b : Pt) : Decidable (OnLine p a b) := by unfold OnLine; infer_instance

def Safe (n : Nat) (s : Board) : Prop :=
  s.Nodup ∧ (∀ a ∈ s, Inside n a) ∧
    ∀ p ∈ s, ∀ a ∈ s, ∀ b ∈ s, p ≠ a → p ≠ b → a ≠ b → ¬ OnLine p a b

instance (n : Nat) (s : Board) : Decidable (Safe n s) := by unfold Safe; infer_instance

-- These are weaker step conditions than single-point updates.
-- The proof allows *any* deletion or insertion without mixing the two.
-- In particular lists may be reordered.
inductive Path (n floor : Nat) (start : Board) : Board → Prop
  | initial : Safe n start → floor ≤ start.length → Path n floor start start
  | move {u v} : Path n floor start u → Safe n v → floor ≤ v.length →
      (u ⊆ v ∨ v ⊆ u) → Path n floor start v

theorem reverse (p a b : Pt) (h : OnLine p a b) : OnLine p b a := by
  unfold OnLine at *
  simp only [Nat.mul_comm, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] at h ⊢
  exact h.symm

theorem rotate (p a b : Pt) (h : OnLine p a b) : OnLine a b p := by
  unfold OnLine at *
  simp only [Nat.add_comm, Nat.add_assoc] at h ⊢
  exact h

def crossCheck (p q r : Pt) : Bool :=
  (p.1 * q.2 + q.1 * r.2 + r.1 * p.2 != p.2 * q.1 + q.2 * r.1 + r.2 * p.1)

def clips (p : Pt) : Board → Bool
  | [] => true
  | q::qs => qs.all (crossCheck p q) && clips p qs

def triples : Board → Bool
  | [] => true
  | p::ps => clips p ps && triples ps

theorem clips_correct {s : Board} {p : Pt} (h : clips p s = true) :
    ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬ OnLine p x y := by
  induction s with
  | nil => simp
  | cons q qs ih =>
    simp only [clips, Bool.and_eq_true, List.all_eq_true] at h
    have excluded : ∀ z ∈ qs, ¬ OnLine p q z := by
      intro z hz
      have ok := h.1 z hz
      simpa only [crossCheck, bne_iff_ne, OnLine] using ok
    intro x hix y hiy ne line
    rcases List.mem_cons.mp hix with rfl|hx
    · rcases List.mem_cons.mp hiy with rfl|hy
      · exact ne rfl
      · exact excluded _ hy line
    · rcases List.mem_cons.mp hiy with rfl|hy
      · exact excluded _ hx (reverse _ _ _ line)
      · exact ih h.2 _ hx _ hy ne line

theorem triples_correct {s : Board} (h : triples s = true) :
    ∀ p ∈ s, ∀ a ∈ s, ∀ b ∈ s, p ≠ a → p ≠ b → a ≠ b → ¬ OnLine p a b := by
  induction s with
  | nil => simp
  | cons q qs ih =>
    simp only [triples, Bool.and_eq_true] at h
    have ex := clips_correct h.1
    intro p hip a hia b hib pa pb ab line
    rcases List.mem_cons.mp hip with rfl|hp
    · exact ex _ ((List.mem_cons.mp hia).resolve_left (Ne.symm pa))
               _ ((List.mem_cons.mp hib).resolve_left (Ne.symm pb)) ab line
    · rcases List.mem_cons.mp hia with rfl|ha
      · exact ex _ ((List.mem_cons.mp hib).resolve_left (Ne.symm ab)) _ hp
             (Ne.symm pb) (rotate _ _ _ line)
      · rcases List.mem_cons.mp hib with rfl|hb
        · exact ex _ hp _ ha pa (rotate _ _ _ (rotate _ _ _ line))
        · exact ih h.2 _ hp _ ha _ hb pa pb ab line

theorem certify {n : Nat} {s : Board}
    (ok : s.Nodup ∧ ∀ x ∈ s, Inside n x) (c : triples s = true) : Safe n s :=
  ⟨ok.1,ok.2,triples_correct c⟩

-- Any row can contain at most two points.
def atHeight (u : Board) (j : Nat) := u.filter (fun p => p.2 == j)

theorem row_bound {u : Board} {n : Nat} (safe : Safe n u) (j : Nat) :
    (atHeight u j).length ≤ 2 := by
  have nd : (atHeight u j).Nodup := safe.1.sublist (List.filter_sublist)
  have take : ∀ x ∈ atHeight u j, x ∈ u ∧ x.2 = j := by
    intro x hx
    simpa [atHeight] using hx
  generalize atHeight u j = row at nd take ⊢
  cases row with
  | nil => simp
  | cons a row =>
    cases row with
    | nil => simp
    | cons b row =>
      cases row with
      | nil => simp
      | cons c row =>
        obtain ⟨ha,ya⟩ := take a (by simp)
        obtain ⟨hb,yb⟩ := take b (by simp)
        obtain ⟨hc,yc⟩ := take c (by simp)
        simp only [List.nodup_cons, List.mem_cons, not_or] at nd
        have line : OnLine a b c := by
          unfold OnLine
          rw [ya,yb,yc]
          ac_rfl
        exact False.elim (safe.2.2 a ha b hb c hc nd.1.1 nd.1.2.1 nd.2.1.1 line)

theorem square_bound {n : Nat} {u : Board} (safe : Safe n u) :
    u.length ≤ 2*n := by
  have bound (rows : List Nat) : (rows.flatMap (atHeight u)).length ≤ 2*rows.length := by
    induction rows with
    | nil => simp
    | cons j rows ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      have := row_bound safe j
      omega
  have sub : u ⊆ (List.range n).flatMap (atHeight u) := by
    intro p hp
    exact List.mem_flatMap.mpr ⟨p.2, List.mem_range.mpr (safe.2.1 p hp).2,
      by simp [atHeight,hp]⟩
  simpa using Nat.le_trans (safe.1.length_le_of_subset sub) (bound (List.range n))

-- The path used for the upper bound has exactly one insertion or deletion
-- at each step. All boards really do stay at or above the indicated floor.
inductive Walk (n floor : Nat) (s : Board) : Board → Nat → Prop
  | initial : Safe n s → floor ≤ s.length → Walk n floor s s 0
  | insert {u : Board} {k : Nat} (p : Pt) : Walk n floor s u k → p ∉ u →
      Safe n (p::u) → floor ≤ (p::u).length → Walk n floor s (p::u) (k+1)
  | remove {u : Board} {k : Nat} (p : Pt) : Walk n floor s u k → p ∈ u →
      Safe n (u.erase p) → floor ≤ (u.erase p).length → Walk n floor s (u.erase p) (k+1)

theorem Walk.valid {n floor k : Nat} {s u : Board} (w : Walk n floor s u k) :
    Safe n u ∧ floor ≤ u.length := by
  cases w with
  | initial h l => exact ⟨h,l⟩
  | insert _ _ _ h l => exact ⟨h,l⟩
  | remove _ _ _ h l => exact ⟨h,l⟩

theorem insert_one {n floor k : Nat} {s u : Board} (w : Walk n floor s u k)
    (p : Pt) (test : p ∉ u ∧ Inside n p ∧ clips p u = true) :
    Walk n floor s (p::u) (k+1) := by
  obtain ⟨⟨nd, inside, all⟩, len⟩ := w.valid
  apply Walk.insert p w test.1
  · refine ⟨List.nodup_cons.mpr ⟨test.1,nd⟩,?_,?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|old
      · exact test.2.1
      · exact inside _ old
    · have ex := clips_correct test.2.2
      intro z hiz a hia b hib za zb ab line
      rcases List.mem_cons.mp hiz with rfl|hz
      · exact ex _ ((List.mem_cons.mp hia).resolve_left (Ne.symm za))
                 _ ((List.mem_cons.mp hib).resolve_left (Ne.symm zb)) ab line
      · rcases List.mem_cons.mp hia with rfl|ha
        · exact ex _ ((List.mem_cons.mp hib).resolve_left (Ne.symm ab)) _ hz
               (Ne.symm zb) (rotate _ _ _ line)
        · rcases List.mem_cons.mp hib with rfl|hb
          · exact ex _ hz _ ha za (rotate _ _ _ (rotate _ _ _ line))
          · exact all _ hz _ ha _ hb za zb ab line
  · exact Nat.le_succ_of_le len

theorem remove_one {n floor k : Nat} {s u : Board} (w : Walk n floor s u k)
    (p : Pt) (test : p ∈ u ∧ floor ≤ (u.erase p).length) :
    Walk n floor s (u.erase p) (k+1) := by
  obtain ⟨⟨nd, inside, all⟩, _⟩ := w.valid
  have sub : u.erase p ⊆ u := (List.erase_sublist).subset
  apply Walk.remove p w test.1 _ test.2
  exact ⟨nd.erase p,fun x hx => inside _ (sub hx),
    fun x hx y hy z hz => all _ (sub hx) _ (sub hy) _ (sub hz)⟩

end NoThree10

namespace NoThree10

-- A blocked pair relies on the presence of p. A triple does not.
inductive Threat
  | pair (a b : Pt)
  | triple (a b c : Pt)
  deriving DecidableEq

open Threat

def support : Threat → Board
  | pair a b => [a,b]
  | triple a b c => [a,b,c]

def straight (a b c : Pt) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ OnLine a b c

instance (a b c : Pt) : Decidable (straight a b c) := by
  unfold straight
  infer_instance

def legalThreat (p : Pt) : Threat → Prop
  | pair a b => straight a b p
  | triple a b c => straight a b c

instance (p : Pt) (e : Threat) : Decidable (legalThreat p e) := by
  cases e <;> simp only [legalThreat] <;> infer_instance

def good (C : Board) (p : Pt) (w : List Threat) : Prop :=
  (w.flatMap support).Nodup ∧ w.flatMap support ⊆ C ∧
  ∀ e ∈ w, legalThreat p e

instance (C : Board) (p : Pt) (w : List Threat) : Decidable (good C p w) := by
  unfold good
  infer_instance

def avoid (u : Board) : Threat → Pt
  | pair a b => if a ∈ u then b else a
  | triple a b c => if a ∈ u then (if b ∈ u then c else b) else a

theorem chosen_sublist (u : Board) (w : List Threat) :
    (w.map (avoid u)).Sublist (w.flatMap support) := by
  induction w with
  | nil => exact List.Sublist.slnil
  | cons e rest ih =>
    cases e with
    | pair a b =>
      change ((if a ∈ u then b else a)::rest.map (avoid u)).Sublist
        (a::b::rest.flatMap support)
      split
      · exact (ih.cons_cons b).cons a
      · exact (ih.cons b).cons_cons a
    | triple a b c =>
      change ((if a ∈ u then (if b ∈ u then c else b) else a)::rest.map (avoid u)).Sublist
        (a::b::c::rest.flatMap support)
      split
      · split
        · exact ((ih.cons_cons c).cons b).cons a
        · exact ((ih.cons c).cons_cons b).cons a
      · exact ((ih.cons c).cons b).cons_cons a

theorem absent {u v : Board} {p : Pt} (hv : Safe 10 v) (h : u ⊆ v) (hp : p ∈ v)
    (e : Threat) (ok : legalThreat p e) : avoid u e ∉ u := by
  cases e with
  | pair a b =>
    change straight a b p at ok
    obtain ⟨ab,ap,bp,col⟩ := ok
    simp only [avoid]
    split
    · rename_i ha
      exact fun hb => hv.2.2 a (h ha) b (h hb) p hp ab ap bp col
    · assumption
  | triple a b c =>
    change straight a b c at ok
    obtain ⟨ab,ac,bc,col⟩ := ok
    simp only [avoid]
    split
    · rename_i ha
      split
      · rename_i hb
        exact fun hc => hv.2.2 a (h ha) b (h hb) c (h hc) ab ac bc col
      · assumption
    · assumption

def Bound (C : Board) (p : Pt) (k : Nat) : Prop :=
  ∀ {u v : Board}, Safe 10 u → Safe 10 v → u ⊆ v → u ⊆ C → p ∈ v → u.length ≤ k

theorem packed {C : Board} {p : Pt} {k : Nat} (w : List Threat)
    (test : good C p w) (len : C.length ≤ w.length + k) : Bound C p k := by
  intro u v hu hv sub incl hp
  have distinct := chosen_sublist u w
  have dis : (w.map (avoid u) ++ u).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨distinct.nodup test.1, hu.1, ?_⟩
    intro a ha b hb eq
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    exact absent hv sub hp e (test.2.2 e he) (eq.symm ▸ hb)
  have ins : w.map (avoid u) ++ u ⊆ C := by
    intro z hz
    rcases List.mem_append.mp hz with h | h
    · exact test.2.1 (distinct.subset h)
    · exact incl h
  have le := dis.length_le_of_subset ins
  rw [List.length_append,List.length_map] at le
  exact Nat.le_of_add_le_add_left (Nat.le_trans le len)

theorem without {u C : Board} {x : Pt} (sub : u ⊆ C) (hx : x ∉ u) :
    u ⊆ C.erase x := by
  intro t ht
  have neq : t ≠ x := fun eq => hx (eq ▸ ht)
  exact (List.mem_erase_of_ne neq).mpr (sub ht)

-- Branch only on an ordinary collinear triple, none of which can be
-- wholly contained in u. The three children may overlap.
theorem branch {C : Board} {p : Pt} {k : Nat} (a b c : Pt)
    (line : straight a b c)
    (A : Bound (C.erase a) p k) (B : Bound (C.erase b) p k)
    (D : Bound (C.erase c) p k) : Bound C p k := by
  intro u v hu hv sub incl hp
  by_cases ha : a ∈ u
  · by_cases hb : b ∈ u
    · have hc : c ∉ u := fun hc =>
        hu.2.2 a ha b hb c hc line.1 line.2.1 line.2.2.1 line.2.2.2
      exact D hu hv sub (without incl hc) hp
    · exact B hu hv sub (without incl hb) hp
  · exact A hu hv sub (without incl ha) hp

def start : Board := [(7,0),(8,0),(0,1),(3,1),(2,2),(4,2),(9,3),(5,4),(8,4),(2,5),(6,5),(0,6),(9,6),(1,7),(4,7),(1,8),(6,8),(5,9),(7,9)]
def cage : Board := [(7,0),(8,0),(0,1),(3,1),(2,2),(4,2),(9,3),(5,4),(8,4),(2,5),(6,5),(0,6),(9,6),(1,7),(4,7),(1,8),(6,8),(5,9),(7,9),(7,3),(8,9),(9,4)]
theorem safeStart : Safe 10 start := certify (by decide +kernel) (by decide +kernel)
theorem start_in : start ⊆ cage := by decide +kernel

-- Three disjoint triples already rule out twenty points inside the cage.
theorem small (p : Pt) : Bound cage p 19 := by
  apply packed [triple (7,0) (7,3) (7,9), triple (8,0) (8,4) (8,9), triple (9,3) (9,4) (9,6)]
  · refine ⟨by decide +kernel, by decide +kernel, ?_⟩
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl|rfl|rfl <;> simp only [legalThreat] <;> decide +kernel
  · decide +kernel

theorem outside00 : Bound cage (0,0) 16 :=
  branch (3,1) (7,3) (9,4) (by decide +kernel)
    (packed [pair (0,1) (0,6), pair (4,2) (8,4), triple (4,7) (6,8) (8,9), triple (7,0) (7,3) (7,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel))
    (packed [pair (0,1) (0,6), pair (4,2) (8,4), pair (7,0) (8,0), triple (5,9) (7,9) (8,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel))
    (packed [pair (0,1) (0,6), pair (3,1) (9,3), pair (4,2) (8,4), triple (4,7) (6,8) (8,9), triple (7,0) (7,3) (7,9)] (by decide +kernel) (by decide +kernel))

theorem outside02 : Bound cage (0,2) 16 :=
  branch (4,7) (6,8) (8,9) (by decide +kernel)
    (packed [pair (0,1) (0,6), pair (2,2) (4,2), triple (7,0) (7,3) (7,9), triple (8,0) (8,4) (8,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel))
    (packed [pair (0,1) (0,6), pair (2,2) (4,2), triple (7,0) (7,3) (7,9), triple (8,0) (8,4) (8,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel))
    (packed [pair (0,1) (0,6), pair (2,2) (4,2), pair (6,8) (7,9), triple (5,9) (7,3) (8,0), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel))

theorem outside03 : Bound cage (0,3) 16 :=
  packed [pair (0,1) (0,6), pair (2,5) (4,7), pair (6,5) (9,6), pair (7,3) (9,3), triple (5,4) (8,4) (9,4), triple (5,9) (7,9) (8,9)] (by decide +kernel) (by decide +kernel)

theorem outside04 : Bound cage (0,4) 16 :=
  packed [pair (0,1) (0,6), pair (2,2) (3,1), pair (4,2) (8,0), pair (5,4) (8,4), triple (4,7) (6,8) (8,9), triple (7,0) (7,3) (7,9)] (by decide +kernel) (by decide +kernel)

theorem outside05 : Bound cage (0,5) 16 :=
  packed [pair (0,1) (0,6), pair (2,5) (6,5), pair (4,7) (6,8), triple (7,0) (7,3) (7,9), triple (8,0) (8,4) (8,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel)

theorem outside07 : Bound cage (0,7) 16 :=
  branch (5,9) (7,3) (8,0) (by decide +kernel)
    (packed [pair (0,1) (0,6), pair (1,7) (4,7), triple (7,0) (7,3) (7,9), triple (8,0) (8,4) (8,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel))
    (packed [pair (0,1) (0,6), pair (1,7) (4,7), pair (2,5) (7,0), triple (8,0) (8,4) (8,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel))
    (packed [pair (0,1) (0,6), pair (1,7) (4,7), pair (2,5) (7,0), triple (5,9) (7,9) (8,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel))

theorem outside08 : Bound cage (0,8) 16 :=
  packed [pair (0,1) (0,6), pair (1,7) (8,0), pair (2,5) (4,2), pair (6,5) (8,4), triple (4,7) (6,8) (8,9), triple (7,0) (7,3) (7,9)] (by decide +kernel) (by decide +kernel)

theorem outside09 : Bound cage (0,9) 16 :=
  packed [pair (0,1) (0,6), pair (1,7) (2,5), pair (1,8) (5,4), pair (5,9) (7,9), pair (6,5) (9,3), triple (3,1) (7,3) (9,4)] (by decide +kernel) (by decide +kernel)

theorem outside10 : Bound cage (1,0) 16 :=
  packed [pair (1,7) (1,8), pair (3,1) (7,3), pair (5,4) (6,5), pair (7,0) (8,0), triple (5,9) (7,9) (8,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel)

theorem outside11 : Bound cage (1,1) 16 :=
  packed [pair (0,1) (3,1), pair (1,7) (1,8), pair (4,7) (5,9), triple (7,0) (7,3) (7,9), triple (8,0) (8,4) (8,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel)

theorem outside12 : Bound cage (1,2) 16 :=
  branch (5,4) (8,4) (9,4) (by decide +kernel)
    (packed [pair (1,7) (1,8), pair (2,2) (4,2), triple (7,0) (7,3) (7,9), triple (8,0) (8,4) (8,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel))
    (packed [pair (1,7) (1,8), pair (2,2) (4,2), triple (4,7) (6,8) (8,9), triple (7,0) (7,3) (7,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel))
    (packed [pair (1,7) (1,8), pair (2,2) (4,2), pair (5,4) (9,6), triple (7,0) (7,3) (7,9), triple (8,0) (8,4) (8,9)] (by decide +kernel) (by decide +kernel))

theorem outside13 : Bound cage (1,3) 16 :=
  packed [pair (0,1) (2,5), pair (1,7) (1,8), pair (2,2) (3,1), triple (7,0) (7,3) (7,9), triple (8,0) (8,4) (8,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel)

theorem outside14 : Bound cage (1,4) 16 :=
  packed [pair (0,6) (2,2), pair (1,7) (1,8), pair (4,2) (7,0), pair (5,4) (8,4), triple (4,7) (6,8) (8,9), triple (5,9) (7,3) (8,0)] (by decide +kernel) (by decide +kernel)

theorem outside15 : Bound cage (1,5) 16 :=
  packed [pair (0,6) (4,2), pair (1,7) (1,8), pair (2,5) (6,5), pair (4,7) (7,9), pair (5,4) (9,3), triple (3,1) (7,3) (9,4)] (by decide +kernel) (by decide +kernel)

theorem outside16 : Bound cage (1,6) 16 :=
  packed [pair (0,6) (9,6), pair (1,7) (1,8), pair (2,5) (7,0), triple (4,7) (6,8) (8,9), triple (5,4) (8,4) (9,4), triple (5,9) (7,3) (8,0)] (by decide +kernel) (by decide +kernel)

theorem outside19 : Bound cage (1,9) 16 :=
  branch (5,9) (7,3) (8,0) (by decide +kernel)
    (packed [pair (1,7) (1,8), pair (2,5) (3,1), triple (7,0) (7,3) (7,9), triple (8,0) (8,4) (8,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel))
    (packed [pair (1,7) (1,8), pair (2,5) (3,1), pair (5,9) (7,9), triple (8,0) (8,4) (8,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel))
    (packed [pair (1,7) (1,8), pair (2,5) (3,1), triple (4,7) (6,8) (8,9), triple (7,0) (7,3) (7,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel))

theorem outside20 : Bound cage (2,0) 16 :=
  branch (5,9) (7,3) (8,0) (by decide +kernel)
    (packed [pair (2,2) (2,5), pair (3,1) (4,2), triple (7,0) (7,3) (7,9), triple (8,0) (8,4) (8,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel))
    (packed [pair (2,2) (2,5), pair (3,1) (4,2), pair (7,0) (8,0), triple (5,9) (7,9) (8,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel))
    (packed [pair (2,2) (2,5), pair (3,1) (4,2), triple (4,7) (6,8) (8,9), triple (7,0) (7,3) (7,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel))

theorem outside21 : Bound cage (2,1) 16 :=
  packed [pair (0,1) (3,1), pair (2,2) (2,5), pair (4,2) (8,4), pair (5,4) (6,5), triple (4,7) (6,8) (8,9), triple (7,0) (7,3) (7,9)] (by decide +kernel) (by decide +kernel)

theorem outside23 : Bound cage (2,3) 16 :=
  packed [pair (0,1) (8,9), pair (2,2) (2,5), pair (4,2) (8,0), pair (4,7) (5,9), triple (7,0) (7,3) (7,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel)

theorem outside24 : Bound cage (2,4) 16 :=
  packed [pair (0,1) (4,7), pair (0,6) (4,2), pair (1,7) (3,1), pair (2,2) (2,5), pair (5,4) (8,4), pair (6,8) (7,9)] (by decide +kernel) (by decide +kernel)

theorem outside26 : Bound cage (2,6) 16 :=
  packed [pair (0,6) (9,6), pair (1,7) (8,0), pair (1,8) (4,2), pair (2,2) (2,5), triple (4,7) (6,8) (8,9), triple (5,4) (8,4) (9,4)] (by decide +kernel) (by decide +kernel)

theorem outside27 : Bound cage (2,7) 16 :=
  packed [pair (1,8) (5,4), pair (2,2) (2,5), pair (6,5) (8,4), triple (4,7) (6,8) (8,9), triple (7,0) (7,3) (7,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel)

theorem outside28 : Bound cage (2,8) 16 :=
  packed [pair (0,6) (1,7), pair (2,2) (2,5), pair (5,4) (8,0), triple (4,7) (6,8) (8,9), triple (7,0) (7,3) (7,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel)

theorem outside29 : Bound cage (2,9) 16 :=
  branch (5,9) (7,3) (8,0) (by decide +kernel)
    (packed [pair (2,2) (2,5), pair (4,7) (6,5), triple (7,0) (7,3) (7,9), triple (8,0) (8,4) (8,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel))
    (packed [pair (2,2) (2,5), pair (4,7) (6,5), pair (5,9) (7,9), triple (8,0) (8,4) (8,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel))
    (packed [pair (2,2) (2,5), pair (4,7) (6,5), pair (5,9) (8,9), triple (7,0) (7,3) (7,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel))

theorem outside30 : Bound cage (3,0) 16 :=
  branch (5,9) (7,3) (8,0) (by decide +kernel)
    (packed [pair (0,6) (2,2), pair (4,2) (5,4), triple (7,0) (7,3) (7,9), triple (8,0) (8,4) (8,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel))
    (packed [pair (0,6) (2,2), pair (4,2) (5,4), pair (7,0) (8,0), triple (5,9) (7,9) (8,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel))
    (packed [pair (0,6) (2,2), pair (4,2) (5,4), triple (4,7) (6,8) (8,9), triple (7,0) (7,3) (7,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel))

theorem outside32 : Bound cage (3,2) 16 :=
  packed [pair (1,8) (2,5), pair (2,2) (4,2), pair (5,4) (6,5), triple (7,0) (7,3) (7,9), triple (8,0) (8,4) (8,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel)

theorem outside33 : Bound cage (3,3) 16 :=
  packed [pair (0,1) (6,5), pair (0,6) (4,2), pair (1,7) (2,5), triple (7,0) (7,3) (7,9), triple (8,0) (8,4) (8,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel)

theorem outside34 : Bound cage (3,4) 16 :=
  packed [pair (1,8) (4,2), pair (2,5) (7,0), pair (6,5) (9,6), triple (4,7) (6,8) (8,9), triple (5,4) (8,4) (9,4), triple (5,9) (7,3) (8,0)] (by decide +kernel) (by decide +kernel)

theorem outside35 : Bound cage (3,5) 16 :=
  packed [pair (2,5) (6,5), pair (4,7) (5,9), pair (5,4) (7,3), pair (6,8) (7,9), triple (8,0) (8,4) (8,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel)

theorem outside36 : Bound cage (3,6) 16 :=
  packed [pair (0,6) (9,6), pair (1,7) (9,3), pair (1,8) (5,4), pair (2,5) (4,7), pair (6,5) (9,4), triple (7,0) (7,3) (7,9)] (by decide +kernel) (by decide +kernel)

theorem outside37 : Bound cage (3,7) 16 :=
  packed [pair (0,1) (2,5), pair (0,6) (6,8), pair (1,7) (4,7), pair (1,8) (9,4), pair (6,5) (9,3), triple (7,0) (7,3) (7,9)] (by decide +kernel) (by decide +kernel)

theorem outside38 : Bound cage (3,8) 16 :=
  packed [pair (1,7) (5,9), pair (1,8) (6,8), pair (4,7) (6,5), triple (7,0) (7,3) (7,9), triple (8,0) (8,4) (8,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel)

theorem outside39 : Bound cage (3,9) 16 :=
  branch (3,1) (7,3) (9,4) (by decide +kernel)
    (branch (5,4) (8,4) (9,4) (by decide +kernel)
      (packed [pair (0,6) (1,7), triple (7,0) (7,3) (7,9), triple (8,0) (8,4) (8,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel))
      (packed [pair (0,6) (1,7), triple (4,7) (6,8) (8,9), triple (7,0) (7,3) (7,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel))
      (packed [pair (0,6) (1,7), pair (8,4) (9,3), triple (4,7) (6,8) (8,9), triple (7,0) (7,3) (7,9)] (by decide +kernel) (by decide +kernel)))
    (branch (5,4) (8,4) (9,4) (by decide +kernel)
      (packed [pair (0,6) (1,7), pair (5,9) (7,9), triple (8,0) (8,4) (8,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel))
      (packed [pair (0,6) (1,7), pair (5,9) (7,9), triple (4,7) (6,8) (8,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel))
      (packed [pair (0,6) (1,7), pair (5,9) (7,9), pair (8,4) (9,3), triple (4,7) (6,8) (8,9)] (by decide +kernel) (by decide +kernel)))
    (branch (5,9) (7,3) (8,0) (by decide +kernel)
      (packed [pair (0,6) (1,7), pair (8,4) (9,3), triple (4,7) (6,8) (8,9), triple (7,0) (7,3) (7,9)] (by decide +kernel) (by decide +kernel))
      (packed [pair (0,6) (1,7), pair (5,9) (7,9), pair (8,4) (9,3), triple (4,7) (6,8) (8,9)] (by decide +kernel) (by decide +kernel))
      (packed [pair (0,6) (1,7), pair (8,4) (9,3), triple (4,7) (6,8) (8,9), triple (7,0) (7,3) (7,9)] (by decide +kernel) (by decide +kernel)))

theorem outside40 : Bound cage (4,0) 16 :=
  packed [pair (2,2) (3,1), pair (4,2) (4,7), pair (5,4) (6,8), pair (7,0) (8,0), pair (7,3) (8,4), triple (5,9) (7,9) (8,9)] (by decide +kernel) (by decide +kernel)

theorem outside41 : Bound cage (4,1) 16 :=
  packed [pair (0,1) (3,1), pair (1,7) (2,5), pair (4,2) (4,7), triple (7,0) (7,3) (7,9), triple (8,0) (8,4) (8,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel)

theorem outside43 : Bound cage (4,3) 16 :=
  packed [pair (0,1) (2,2), pair (2,5) (7,0), pair (3,1) (7,9), pair (5,4) (6,5), triple (4,7) (6,8) (8,9), triple (5,9) (7,3) (8,0)] (by decide +kernel) (by decide +kernel)

theorem outside44 : Bound cage (4,4) 16 :=
  packed [pair (0,6) (2,5), pair (1,7) (8,0), pair (1,8) (7,0), pair (4,2) (4,7), pair (5,4) (8,4), triple (5,9) (7,9) (8,9)] (by decide +kernel) (by decide +kernel)

theorem outside45 : Bound cage (4,5) 16 :=
  packed [pair (0,1) (8,9), pair (0,6) (8,4), pair (1,8) (5,4), pair (2,2) (6,8), pair (2,5) (6,5), pair (3,1) (5,9)] (by decide +kernel) (by decide +kernel)

theorem outside46 : Bound cage (4,6) 16 :=
  packed [pair (4,2) (4,7), pair (5,4) (7,0), pair (6,5) (8,4), pair (6,8) (7,9), triple (5,9) (7,3) (8,0), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel)

theorem outside48 : Bound cage (4,8) 16 :=
  branch (3,1) (7,3) (9,4) (by decide +kernel)
    (packed [pair (1,8) (6,8), pair (4,2) (4,7), triple (7,0) (7,3) (7,9), triple (8,0) (8,4) (8,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel))
    (packed [pair (1,7) (7,9), pair (1,8) (6,8), pair (4,2) (4,7), triple (8,0) (8,4) (8,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel))
    (packed [pair (1,7) (7,9), pair (1,8) (6,8), pair (4,2) (4,7), pair (8,4) (9,3), triple (5,9) (7,3) (8,0)] (by decide +kernel) (by decide +kernel))

theorem outside49 : Bound cage (4,9) 16 :=
  packed [pair (0,1) (2,5), pair (4,2) (4,7), pair (5,9) (7,9), pair (6,5) (7,3), triple (8,0) (8,4) (8,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel)

theorem outside50 : Bound cage (5,0) 16 :=
  branch (3,1) (7,3) (9,4) (by decide +kernel)
    (packed [pair (1,8) (4,2), pair (7,0) (8,0), pair (7,3) (9,6), triple (5,4) (8,4) (9,4), triple (5,9) (7,9) (8,9)] (by decide +kernel) (by decide +kernel))
    (packed [pair (1,8) (4,2), pair (5,4) (5,9), pair (7,0) (8,0), triple (4,7) (6,8) (8,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel))
    (packed [pair (1,8) (4,2), pair (5,4) (5,9), pair (7,0) (8,0), pair (7,3) (9,6), triple (4,7) (6,8) (8,9)] (by decide +kernel) (by decide +kernel))

theorem outside51 : Bound cage (5,1) 16 :=
  packed [pair (0,1) (3,1), pair (0,6) (4,2), pair (2,2) (8,0), pair (5,4) (5,9), pair (6,5) (7,9), pair (7,3) (8,4)] (by decide +kernel) (by decide +kernel)

theorem outside52 : Bound cage (5,2) 16 :=
  packed [pair (2,2) (4,2), pair (2,5) (7,0), pair (3,1) (7,3), pair (5,4) (5,9), triple (8,0) (8,4) (8,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel)

theorem outside53 : Bound cage (5,3) 16 :=
  packed [pair (1,7) (8,0), pair (2,2) (8,4), pair (3,1) (4,2), pair (5,4) (5,9), triple (4,7) (6,8) (8,9), triple (7,0) (7,3) (7,9)] (by decide +kernel) (by decide +kernel)

theorem outside55 : Bound cage (5,5) 16 :=
  packed [pair (2,5) (6,5), pair (4,2) (6,8), pair (5,4) (5,9), triple (7,0) (7,3) (7,9), triple (8,0) (8,4) (8,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel)

theorem outside56 : Bound cage (5,6) 16 :=
  packed [pair (0,6) (9,6), pair (1,8) (9,4), pair (4,7) (6,5), pair (5,4) (5,9), triple (7,0) (7,3) (7,9), triple (8,0) (8,4) (8,9)] (by decide +kernel) (by decide +kernel)

theorem outside57 : Bound cage (5,7) 16 :=
  packed [pair (1,7) (4,7), pair (1,8) (9,6), pair (2,5) (8,9), pair (5,4) (5,9), pair (6,8) (7,9), pair (8,4) (9,3)] (by decide +kernel) (by decide +kernel)

theorem outside58 : Bound cage (5,8) 16 :=
  packed [pair (1,8) (6,8), pair (2,5) (4,7), pair (5,4) (5,9), triple (7,0) (7,3) (7,9), triple (8,0) (8,4) (8,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel)

theorem outside60 : Bound cage (6,0) 16 :=
  packed [pair (0,6) (4,2), pair (6,5) (6,8), pair (7,0) (8,0), pair (8,4) (9,6), triple (3,1) (7,3) (9,4), triple (5,9) (7,9) (8,9)] (by decide +kernel) (by decide +kernel)

theorem outside61 : Bound cage (6,1) 16 :=
  packed [pair (0,1) (3,1), pair (2,5) (7,0), pair (4,2) (8,0), pair (4,7) (5,4), pair (6,5) (6,8), triple (5,9) (7,9) (8,9)] (by decide +kernel) (by decide +kernel)

theorem outside62 : Bound cage (6,2) 16 :=
  packed [pair (1,7) (8,0), pair (2,2) (4,2), pair (5,4) (7,0), pair (6,5) (6,8), pair (7,3) (8,4), triple (5,9) (7,9) (8,9)] (by decide +kernel) (by decide +kernel)

theorem outside63 : Bound cage (6,3) 16 :=
  packed [pair (0,1) (9,4), pair (0,6) (2,5), pair (1,8) (5,4), pair (4,2) (8,4), pair (6,5) (6,8), pair (7,3) (9,3)] (by decide +kernel) (by decide +kernel)

theorem outside64 : Bound cage (6,4) 16 :=
  packed [pair (0,1) (2,2), pair (0,6) (9,3), pair (3,1) (4,2), pair (5,4) (9,4), pair (6,5) (6,8), triple (7,0) (7,3) (7,9)] (by decide +kernel) (by decide +kernel)

theorem outside66 : Bound cage (6,6) 16 :=
  packed [pair (0,6) (9,6), pair (4,2) (5,4), pair (6,5) (6,8), pair (8,4) (9,3), triple (3,1) (7,3) (9,4), triple (5,9) (7,9) (8,9)] (by decide +kernel) (by decide +kernel)

theorem outside67 : Bound cage (6,7) 16 :=
  packed [pair (0,1) (8,9), pair (1,7) (4,7), pair (3,1) (7,9), pair (6,5) (6,8), triple (5,9) (7,3) (8,0), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel)

theorem outside69 : Bound cage (6,9) 16 :=
  branch (5,9) (7,3) (8,0) (by decide +kernel)
    (packed [pair (2,5) (4,7), pair (6,5) (6,8), triple (7,0) (7,3) (7,9), triple (8,0) (8,4) (8,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel))
    (packed [pair (2,5) (4,7), pair (5,9) (7,9), pair (6,5) (6,8), triple (8,0) (8,4) (8,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel))
    (packed [pair (2,5) (4,7), pair (5,9) (8,9), pair (6,5) (6,8), triple (7,0) (7,3) (7,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel))

theorem outside71 : Bound cage (7,1) 16 :=
  packed [pair (0,1) (3,1), pair (1,7) (8,0), pair (5,9) (6,5), triple (4,7) (6,8) (8,9), triple (7,0) (7,3) (7,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel)

theorem outside72 : Bound cage (7,2) 16 :=
  packed [pair (1,8) (5,4), pair (2,2) (4,2), pair (7,0) (7,9), triple (4,7) (6,8) (8,9), triple (5,9) (7,3) (8,0), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel)

theorem outside74 : Bound cage (7,4) 16 :=
  packed [pair (4,7) (6,5), pair (5,4) (8,4), pair (6,8) (8,0), pair (7,0) (7,3), triple (5,9) (7,9) (8,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel)

theorem outside75 : Bound cage (7,5) 16 :=
  packed [pair (1,8) (9,4), pair (2,5) (6,5), pair (3,1) (4,2), pair (5,4) (9,6), pair (7,0) (7,9), pair (8,4) (9,3)] (by decide +kernel) (by decide +kernel)

theorem outside76 : Bound cage (7,6) 16 :=
  packed [pair (0,6) (9,6), pair (1,8) (4,7), pair (5,4) (6,5), pair (5,9) (9,3), pair (7,0) (7,9), triple (3,1) (7,3) (9,4)] (by decide +kernel) (by decide +kernel)

theorem outside77 : Bound cage (7,7) 16 :=
  packed [pair (1,7) (4,7), pair (3,1) (5,4), pair (6,5) (8,9), pair (7,0) (7,9), triple (5,9) (7,3) (8,0), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel)

theorem outside78 : Bound cage (7,8) 16 :=
  packed [pair (0,1) (8,9), pair (1,8) (6,8), pair (4,2) (5,4), pair (7,0) (7,9), triple (5,9) (7,3) (8,0), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel)

theorem outside81 : Bound cage (8,1) 16 :=
  packed [pair (0,1) (3,1), pair (1,8) (5,4), pair (8,0) (8,4), triple (4,7) (6,8) (8,9), triple (7,0) (7,3) (7,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel)

theorem outside82 : Bound cage (8,2) 16 :=
  packed [pair (0,6) (2,5), pair (2,2) (4,2), pair (8,0) (8,4), triple (4,7) (6,8) (8,9), triple (7,0) (7,3) (7,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel)

theorem outside83 : Bound cage (8,3) 16 :=
  packed [pair (0,1) (4,2), pair (2,5) (5,4), pair (4,7) (6,5), pair (7,0) (9,6), pair (8,0) (8,4), triple (3,1) (7,3) (9,4)] (by decide +kernel) (by decide +kernel)

theorem outside85 : Bound cage (8,5) 16 :=
  packed [pair (0,1) (2,2), pair (2,5) (6,5), pair (8,0) (8,4), triple (4,7) (6,8) (8,9), triple (7,0) (7,3) (7,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel)

theorem outside86 : Bound cage (8,6) 16 :=
  packed [pair (2,2) (5,4), pair (3,1) (4,2), pair (8,0) (8,4), triple (4,7) (6,8) (8,9), triple (7,0) (7,3) (7,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel)

theorem outside87 : Bound cage (8,7) 16 :=
  branch (5,9) (7,3) (8,0) (by decide +kernel)
    (packed [pair (5,4) (6,5), pair (8,0) (8,4), triple (4,7) (6,8) (8,9), triple (7,0) (7,3) (7,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel))
    (packed [pair (1,7) (4,7), pair (5,4) (6,5), pair (8,0) (8,4), triple (5,9) (7,9) (8,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel))
    (packed [pair (1,7) (4,7), pair (5,4) (6,5), pair (8,4) (8,9), triple (7,0) (7,3) (7,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel))

theorem outside88 : Bound cage (8,8) 16 :=
  packed [pair (0,6) (4,7), pair (1,8) (6,8), pair (4,2) (6,5), triple (7,0) (7,3) (7,9), triple (8,0) (8,4) (8,9), triple (9,3) (9,4) (9,6)] (by decide +kernel) (by decide +kernel)

theorem outside90 : Bound cage (9,0) 16 :=
  branch (3,1) (7,3) (9,4) (by decide +kernel)
    (branch (5,9) (7,3) (8,0) (by decide +kernel)
      (packed [pair (9,3) (9,6), triple (4,7) (6,8) (8,9), triple (5,4) (8,4) (9,4), triple (7,0) (7,3) (7,9)] (by decide +kernel) (by decide +kernel))
      (packed [pair (7,0) (8,0), pair (9,3) (9,6), triple (5,4) (8,4) (9,4), triple (5,9) (7,9) (8,9)] (by decide +kernel) (by decide +kernel))
      (packed [pair (9,3) (9,6), triple (4,7) (6,8) (8,9), triple (5,4) (8,4) (9,4), triple (7,0) (7,3) (7,9)] (by decide +kernel) (by decide +kernel)))
    (branch (9,3) (9,4) (9,6) (by decide +kernel)
      (packed [pair (1,8) (5,4), pair (7,0) (8,0), pair (9,4) (9,6), triple (5,9) (7,9) (8,9)] (by decide +kernel) (by decide +kernel))
      (packed [pair (1,8) (5,4), pair (7,0) (8,0), pair (9,3) (9,6), triple (5,9) (7,9) (8,9)] (by decide +kernel) (by decide +kernel))
      (packed [pair (1,8) (5,4), pair (7,0) (8,0), pair (9,3) (9,4), triple (5,9) (7,9) (8,9)] (by decide +kernel) (by decide +kernel)))
    (branch (5,9) (7,3) (8,0) (by decide +kernel)
      (packed [pair (1,8) (5,4), pair (9,3) (9,6), triple (7,0) (7,3) (7,9), triple (8,0) (8,4) (8,9)] (by decide +kernel) (by decide +kernel))
      (packed [pair (1,8) (5,4), pair (7,0) (8,0), pair (9,3) (9,6), triple (5,9) (7,9) (8,9)] (by decide +kernel) (by decide +kernel))
      (packed [pair (1,8) (5,4), pair (9,3) (9,6), triple (4,7) (6,8) (8,9), triple (7,0) (7,3) (7,9)] (by decide +kernel) (by decide +kernel)))

theorem outside91 : Bound cage (9,1) 16 :=
  branch (9,3) (9,4) (9,6) (by decide +kernel)
    (packed [pair (0,1) (3,1), pair (1,7) (5,4), pair (9,4) (9,6), triple (7,0) (7,3) (7,9), triple (8,0) (8,4) (8,9)] (by decide +kernel) (by decide +kernel))
    (packed [pair (0,1) (3,1), pair (1,7) (5,4), pair (9,3) (9,6), triple (7,0) (7,3) (7,9), triple (8,0) (8,4) (8,9)] (by decide +kernel) (by decide +kernel))
    (packed [pair (0,1) (3,1), pair (1,7) (5,4), pair (9,3) (9,4), triple (7,0) (7,3) (7,9), triple (8,0) (8,4) (8,9)] (by decide +kernel) (by decide +kernel))

theorem outside92 : Bound cage (9,2) 16 :=
  packed [pair (2,2) (4,2), pair (4,7) (6,5), pair (6,8) (8,4), pair (9,3) (9,6), triple (3,1) (7,3) (9,4), triple (5,9) (7,9) (8,9)] (by decide +kernel) (by decide +kernel)

theorem outside95 : Bound cage (9,5) 16 :=
  branch (5,9) (7,9) (8,9) (by decide +kernel)
    (packed [pair (2,5) (6,5), pair (9,3) (9,6), triple (4,7) (6,8) (8,9), triple (5,4) (8,4) (9,4), triple (7,0) (7,3) (7,9)] (by decide +kernel) (by decide +kernel))
    (packed [pair (2,5) (6,5), pair (9,3) (9,6), triple (4,7) (6,8) (8,9), triple (5,4) (8,4) (9,4), triple (5,9) (7,3) (8,0)] (by decide +kernel) (by decide +kernel))
    (packed [pair (2,5) (6,5), pair (5,9) (6,8), pair (9,3) (9,6), triple (5,4) (8,4) (9,4), triple (7,0) (7,3) (7,9)] (by decide +kernel) (by decide +kernel))

theorem outside97 : Bound cage (9,7) 16 :=
  packed [pair (0,1) (6,5), pair (3,1) (4,2), pair (9,3) (9,6), triple (4,7) (6,8) (8,9), triple (5,4) (8,4) (9,4), triple (7,0) (7,3) (7,9)] (by decide +kernel) (by decide +kernel)

theorem outside98 : Bound cage (9,8) 16 :=
  packed [pair (1,8) (6,8), pair (5,4) (6,5), pair (7,0) (8,4), pair (9,3) (9,6), triple (3,1) (7,3) (9,4), triple (5,9) (7,9) (8,9)] (by decide +kernel) (by decide +kernel)

theorem outside99 : Bound cage (9,9) 16 :=
  packed [pair (0,6) (6,8), pair (3,1) (6,5), pair (7,9) (8,9), pair (9,3) (9,6), triple (5,4) (8,4) (9,4), triple (5,9) (7,3) (8,0)] (by decide +kernel) (by decide +kernel)


theorem all_sites (p : Pt) (h : Inside 10 p) : p ∈ cage ∨ Bound cage p 16 := by
  rcases p with ⟨x,y⟩
  have hx : x < 10 := h.1
  have hy : y < 10 := h.2
  have eqx : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 := by omega
  have eqy : y=0 ∨ y=1 ∨ y=2 ∨ y=3 ∨ y=4 ∨ y=5 ∨ y=6 ∨ y=7 ∨ y=8 ∨ y=9 := by omega
  rcases eqx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases eqy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr outside00
  · exact Or.inl (by decide +kernel)
  · exact Or.inr outside02
  · exact Or.inr outside03
  · exact Or.inr outside04
  · exact Or.inr outside05
  · exact Or.inl (by decide +kernel)
  · exact Or.inr outside07
  · exact Or.inr outside08
  · exact Or.inr outside09
  · exact Or.inr outside10
  · exact Or.inr outside11
  · exact Or.inr outside12
  · exact Or.inr outside13
  · exact Or.inr outside14
  · exact Or.inr outside15
  · exact Or.inr outside16
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr outside19
  · exact Or.inr outside20
  · exact Or.inr outside21
  · exact Or.inl (by decide +kernel)
  · exact Or.inr outside23
  · exact Or.inr outside24
  · exact Or.inl (by decide +kernel)
  · exact Or.inr outside26
  · exact Or.inr outside27
  · exact Or.inr outside28
  · exact Or.inr outside29
  · exact Or.inr outside30
  · exact Or.inl (by decide +kernel)
  · exact Or.inr outside32
  · exact Or.inr outside33
  · exact Or.inr outside34
  · exact Or.inr outside35
  · exact Or.inr outside36
  · exact Or.inr outside37
  · exact Or.inr outside38
  · exact Or.inr outside39
  · exact Or.inr outside40
  · exact Or.inr outside41
  · exact Or.inl (by decide +kernel)
  · exact Or.inr outside43
  · exact Or.inr outside44
  · exact Or.inr outside45
  · exact Or.inr outside46
  · exact Or.inl (by decide +kernel)
  · exact Or.inr outside48
  · exact Or.inr outside49
  · exact Or.inr outside50
  · exact Or.inr outside51
  · exact Or.inr outside52
  · exact Or.inr outside53
  · exact Or.inl (by decide +kernel)
  · exact Or.inr outside55
  · exact Or.inr outside56
  · exact Or.inr outside57
  · exact Or.inr outside58
  · exact Or.inl (by decide +kernel)
  · exact Or.inr outside60
  · exact Or.inr outside61
  · exact Or.inr outside62
  · exact Or.inr outside63
  · exact Or.inr outside64
  · exact Or.inl (by decide +kernel)
  · exact Or.inr outside66
  · exact Or.inr outside67
  · exact Or.inl (by decide +kernel)
  · exact Or.inr outside69
  · exact Or.inl (by decide +kernel)
  · exact Or.inr outside71
  · exact Or.inr outside72
  · exact Or.inl (by decide +kernel)
  · exact Or.inr outside74
  · exact Or.inr outside75
  · exact Or.inr outside76
  · exact Or.inr outside77
  · exact Or.inr outside78
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr outside81
  · exact Or.inr outside82
  · exact Or.inr outside83
  · exact Or.inl (by decide +kernel)
  · exact Or.inr outside85
  · exact Or.inr outside86
  · exact Or.inr outside87
  · exact Or.inr outside88
  · exact Or.inl (by decide +kernel)
  · exact Or.inr outside90
  · exact Or.inr outside91
  · exact Or.inr outside92
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr outside95
  · exact Or.inl (by decide +kernel)
  · exact Or.inr outside97
  · exact Or.inr outside98
  · exact Or.inr outside99

theorem locked {t : Board} (w : Path 10 17 start t) :
    t ⊆ cage ∧ Safe 10 t ∧ 17 ≤ t.length := by
  induction w with
  | initial hs hl => exact ⟨start_in,hs,hl⟩
  | @move u v _ hv hl change ih =>
    obtain ⟨hu,su,lu⟩ := ih
    refine ⟨?_,hv,hl⟩
    rcases change with inc|dec
    · intro p hp
      rcases all_sites p (hv.2.1 _ hp) with known|limit
      · exact known
      · have h := limit su hv inc hu hp
        omega
    · exact List.Subset.trans dec hu

theorem lower {t : Board} (w : Path 10 17 start t) : t.length ≤ 19 := by
  obtain ⟨sub,ht,len⟩ := locked w
  obtain ⟨p,hp⟩ := List.exists_mem_of_length_pos (show t.length > 0 by omega)
  exact small p ht ht (fun _ h => h) sub hp

theorem route0 : Walk 10 16 start start 0 := Walk.initial safeStart (by decide)

def state1 : Board := [(7,0),(8,0),(0,1),(3,1),(2,2),(4,2),(9,3),(5,4),(8,4),(6,5),(0,6),(9,6),(1,7),(4,7),(1,8),(6,8),(5,9),(7,9)]
theorem route1 : Walk 10 16 start state1 1 :=
  remove_one route0 (2,5) (by decide +kernel)

def state2 : Board := [(7,0),(8,0),(0,1),(3,1),(2,2),(9,3),(5,4),(8,4),(6,5),(0,6),(9,6),(1,7),(4,7),(1,8),(6,8),(5,9),(7,9)]
theorem route2 : Walk 10 16 start state2 2 :=
  remove_one route1 (4,2) (by decide +kernel)

def state3 : Board := [(7,0),(8,0),(0,1),(3,1),(2,2),(9,3),(5,4),(8,4),(6,5),(0,6),(9,6),(1,7),(4,7),(1,8),(6,8),(7,9)]
theorem route3 : Walk 10 16 start state3 3 :=
  remove_one route2 (5,9) (by decide +kernel)

def state4 : Board := [(2,3),(7,0),(8,0),(0,1),(3,1),(2,2),(9,3),(5,4),(8,4),(6,5),(0,6),(9,6),(1,7),(4,7),(1,8),(6,8),(7,9)]
theorem route4 : Walk 10 16 start state4 4 :=
  insert_one route3 (2,3) (by decide +kernel)

def state5 : Board := [(4,9),(2,3),(7,0),(8,0),(0,1),(3,1),(2,2),(9,3),(5,4),(8,4),(6,5),(0,6),(9,6),(1,7),(4,7),(1,8),(6,8),(7,9)]
theorem route5 : Walk 10 16 start state5 5 :=
  insert_one route4 (4,9) (by decide +kernel)

def state6 : Board := [(5,2),(4,9),(2,3),(7,0),(8,0),(0,1),(3,1),(2,2),(9,3),(5,4),(8,4),(6,5),(0,6),(9,6),(1,7),(4,7),(1,8),(6,8),(7,9)]
theorem route6 : Walk 10 16 start state6 6 :=
  insert_one route5 (5,2) (by decide +kernel)

def state7 : Board := [(5,2),(4,9),(2,3),(7,0),(8,0),(0,1),(3,1),(2,2),(5,4),(8,4),(6,5),(0,6),(9,6),(1,7),(4,7),(1,8),(6,8),(7,9)]
theorem route7 : Walk 10 16 start state7 7 :=
  remove_one route6 (9,3) (by decide +kernel)

def state8 : Board := [(9,5),(5,2),(4,9),(2,3),(7,0),(8,0),(0,1),(3,1),(2,2),(5,4),(8,4),(6,5),(0,6),(9,6),(1,7),(4,7),(1,8),(6,8),(7,9)]
theorem route8 : Walk 10 16 start state8 8 :=
  insert_one route7 (9,5) (by decide +kernel)

def state9 : Board := [(9,5),(5,2),(4,9),(2,3),(7,0),(8,0),(3,1),(2,2),(5,4),(8,4),(6,5),(0,6),(9,6),(1,7),(4,7),(1,8),(6,8),(7,9)]
theorem route9 : Walk 10 16 start state9 9 :=
  remove_one route8 (0,1) (by decide +kernel)

def state10 : Board := [(9,5),(5,2),(4,9),(2,3),(7,0),(8,0),(3,1),(2,2),(8,4),(6,5),(0,6),(9,6),(1,7),(4,7),(1,8),(6,8),(7,9)]
theorem route10 : Walk 10 16 start state10 10 :=
  remove_one route9 (5,4) (by decide +kernel)

def state11 : Board := [(3,3),(9,5),(5,2),(4,9),(2,3),(7,0),(8,0),(3,1),(2,2),(8,4),(6,5),(0,6),(9,6),(1,7),(4,7),(1,8),(6,8),(7,9)]
theorem route11 : Walk 10 16 start state11 11 :=
  insert_one route10 (3,3) (by decide +kernel)

def state12 : Board := [(3,3),(9,5),(5,2),(4,9),(2,3),(7,0),(8,0),(3,1),(8,4),(6,5),(0,6),(9,6),(1,7),(4,7),(1,8),(6,8),(7,9)]
theorem route12 : Walk 10 16 start state12 12 :=
  remove_one route11 (2,2) (by decide +kernel)

def state13 : Board := [(2,1),(3,3),(9,5),(5,2),(4,9),(2,3),(7,0),(8,0),(3,1),(8,4),(6,5),(0,6),(9,6),(1,7),(4,7),(1,8),(6,8),(7,9)]
theorem route13 : Walk 10 16 start state13 13 :=
  insert_one route12 (2,1) (by decide +kernel)

def state14 : Board := [(2,1),(3,3),(9,5),(5,2),(4,9),(2,3),(7,0),(3,1),(8,4),(6,5),(0,6),(9,6),(1,7),(4,7),(1,8),(6,8),(7,9)]
theorem route14 : Walk 10 16 start state14 14 :=
  remove_one route13 (8,0) (by decide +kernel)

def state15 : Board := [(0,4),(2,1),(3,3),(9,5),(5,2),(4,9),(2,3),(7,0),(3,1),(8,4),(6,5),(0,6),(9,6),(1,7),(4,7),(1,8),(6,8),(7,9)]
theorem route15 : Walk 10 16 start state15 15 :=
  insert_one route14 (0,4) (by decide +kernel)

def state16 : Board := [(5,0),(0,4),(2,1),(3,3),(9,5),(5,2),(4,9),(2,3),(7,0),(3,1),(8,4),(6,5),(0,6),(9,6),(1,7),(4,7),(1,8),(6,8),(7,9)]
theorem route16 : Walk 10 16 start state16 16 :=
  insert_one route15 (5,0) (by decide +kernel)

def state17 : Board := [(8,2),(5,0),(0,4),(2,1),(3,3),(9,5),(5,2),(4,9),(2,3),(7,0),(3,1),(8,4),(6,5),(0,6),(9,6),(1,7),(4,7),(1,8),(6,8),(7,9)]
theorem route17 : Walk 10 16 start state17 17 :=
  insert_one route16 (8,2) (by decide +kernel)

-- Cheapest first outside insertion.
theorem at_least_two (p : Pt) (h : Inside 10 p) : p ∈ start ∨ Bound start p 17 := by
  rcases p with ⟨x,y⟩
  have hx : x < 10 := h.1
  have hy : y < 10 := h.2
  have eqx : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 := by omega
  have eqy : y=0 ∨ y=1 ∨ y=2 ∨ y=3 ∨ y=4 ∨ y=5 ∨ y=6 ∨ y=7 ∨ y=8 ∨ y=9 := by omega
  rcases eqx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases eqy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (packed [pair (0,1) (0,6), pair (3,1) (9,3)] (by decide +kernel) (by decide +kernel))
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (packed [pair (0,1) (0,6), pair (2,2) (4,2)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (0,1) (0,6), pair (2,5) (4,7)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (0,1) (0,6), pair (2,2) (3,1)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (0,1) (0,6), pair (2,5) (6,5)] (by decide +kernel) (by decide +kernel))
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (packed [pair (0,1) (0,6), pair (1,7) (4,7)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (0,1) (0,6), pair (1,7) (8,0)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (0,1) (0,6), pair (1,7) (2,5)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (1,7) (1,8), pair (5,4) (6,5)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (0,1) (3,1), pair (1,7) (1,8)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (1,7) (1,8), pair (2,2) (4,2)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (0,1) (2,5), pair (1,7) (1,8)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (0,6) (2,2), pair (1,7) (1,8)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (0,6) (4,2), pair (1,7) (1,8)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (0,6) (9,6), pair (1,7) (1,8)] (by decide +kernel) (by decide +kernel))
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (packed [pair (1,7) (1,8), pair (2,5) (3,1)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (2,2) (2,5), pair (3,1) (4,2)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (0,1) (3,1), pair (2,2) (2,5)] (by decide +kernel) (by decide +kernel))
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (packed [pair (2,2) (2,5), pair (4,2) (8,0)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (0,1) (4,7), pair (0,6) (4,2)] (by decide +kernel) (by decide +kernel))
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (packed [pair (0,6) (9,6), pair (1,7) (8,0)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (1,7) (4,7), pair (1,8) (5,4)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (0,6) (1,7), pair (1,8) (6,8)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (2,2) (2,5), pair (4,7) (6,5)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (0,6) (2,2), pair (4,2) (5,4)] (by decide +kernel) (by decide +kernel))
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (packed [pair (1,8) (2,5), pair (2,2) (4,2)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (0,1) (6,5), pair (0,6) (4,2)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (1,8) (4,2), pair (2,5) (7,0)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (0,6) (9,3), pair (1,7) (8,0)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (0,6) (9,6), pair (1,7) (9,3)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (0,1) (2,5), pair (0,6) (6,8)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (1,7) (5,9), pair (1,8) (6,8)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (0,6) (1,7), pair (5,9) (7,9)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (2,2) (3,1), pair (4,2) (4,7)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (0,1) (3,1), pair (1,7) (2,5)] (by decide +kernel) (by decide +kernel))
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (packed [pair (0,1) (2,2), pair (0,6) (8,0)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (0,6) (2,5), pair (1,7) (8,0)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (0,6) (8,4), pair (1,8) (5,4)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (0,6) (9,6), pair (4,2) (4,7)] (by decide +kernel) (by decide +kernel))
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (packed [pair (1,7) (7,9), pair (1,8) (6,8)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (0,1) (2,5), pair (4,2) (4,7)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (1,8) (4,2), pair (5,4) (5,9)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (0,1) (3,1), pair (0,6) (4,2)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (2,2) (4,2), pair (2,5) (7,0)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (1,7) (8,0), pair (2,2) (8,4)] (by decide +kernel) (by decide +kernel))
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (packed [pair (1,7) (9,3), pair (2,5) (6,5)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (0,6) (9,6), pair (4,7) (6,5)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (1,7) (4,7), pair (1,8) (9,6)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (1,8) (6,8), pair (2,5) (4,7)] (by decide +kernel) (by decide +kernel))
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (packed [pair (0,6) (4,2), pair (6,5) (6,8)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (0,1) (3,1), pair (2,5) (7,0)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (1,7) (8,0), pair (2,2) (4,2)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (0,6) (2,5), pair (1,8) (5,4)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (0,1) (2,2), pair (0,6) (9,3)] (by decide +kernel) (by decide +kernel))
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (packed [pair (0,6) (9,6), pair (4,2) (5,4)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (1,7) (4,7), pair (3,1) (7,9)] (by decide +kernel) (by decide +kernel))
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (packed [pair (2,5) (4,7), pair (5,9) (7,9)] (by decide +kernel) (by decide +kernel))
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (packed [pair (0,1) (3,1), pair (1,7) (8,0)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (1,8) (5,4), pair (2,2) (4,2)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (5,9) (8,0), pair (7,0) (7,9)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (1,7) (9,3), pair (4,7) (6,5)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (2,5) (6,5), pair (3,1) (4,2)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (0,6) (9,6), pair (1,8) (4,7)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (1,7) (4,7), pair (3,1) (5,4)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (1,8) (6,8), pair (4,2) (5,4)] (by decide +kernel) (by decide +kernel))
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (packed [pair (0,1) (3,1), pair (1,8) (5,4)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (0,6) (2,5), pair (2,2) (4,2)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (0,1) (4,2), pair (2,5) (5,4)] (by decide +kernel) (by decide +kernel))
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (packed [pair (0,1) (2,2), pair (2,5) (6,5)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (0,6) (9,6), pair (2,2) (5,4)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (1,7) (4,7), pair (5,4) (6,5)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (0,6) (4,7), pair (1,8) (6,8)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (4,7) (6,8), pair (5,9) (7,9)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (1,8) (5,4), pair (7,0) (8,0)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (0,1) (3,1), pair (1,7) (5,4)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (2,2) (4,2), pair (4,7) (6,5)] (by decide +kernel) (by decide +kernel))
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (packed [pair (5,4) (8,4), pair (9,3) (9,6)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (2,5) (6,5), pair (5,9) (6,8)] (by decide +kernel) (by decide +kernel))
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (packed [pair (0,1) (6,5), pair (1,7) (4,7)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (1,8) (6,8), pair (5,4) (6,5)] (by decide +kernel) (by decide +kernel))
  · exact Or.inr (packed [pair (0,6) (6,8), pair (3,1) (6,5)] (by decide +kernel) (by decide +kernel))

def afterTwo : Board := (start.erase (8,0)).erase (7,0)
theorem two_suffice :
    afterTwo ⊆ start ∧ afterTwo.length = 17 ∧ (7,3) ∉ start ∧
    Safe 10 ((7,3)::afterTwo) :=
  ⟨by decide +kernel, rfl, by decide +kernel, certify (by decide +kernel) (by decide +kernel)⟩

theorem exact_barrier :
    Safe 10 start ∧ start.length = 19 ∧
    (∀ p, Inside 10 p → p ∈ start ∨ Bound start p 17) ∧
    (∃ s : Board, s ⊆ start ∧ s.length = 17 ∧ (7,3) ∉ start ∧ Safe 10 ((7,3)::s)) ∧
    (∀ u : Board, Safe 10 u → u.length ≤ 20) ∧
    (∃ t : Board, Safe 10 t ∧ t.length = 20 ∧ Walk 10 16 start t 17) ∧
    (∀ t : Board, Path 10 17 start t → t.length ≤ 19) :=
  ⟨safeStart, rfl, at_least_two, ⟨afterTwo,two_suffice⟩, fun _ h => square_bound h,
   ⟨state17,route17.valid.1,rfl,route17⟩, fun _ h => lower h⟩

#print axioms exact_barrier
end NoThree10
