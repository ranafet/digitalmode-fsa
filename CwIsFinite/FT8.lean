import CwIsFinite.DFA
import CwIsFinite.RadioAmateurLemma

/-- FT8 channel symbols are the eight possible 3-bit tone values. -/
abbrev FT8Tone := Fin 8

/-- The seven-tone Costas sync word used in each FT8 sync block. -/
def ft8CostasTone (position : Nat) : FT8Tone :=
  match position % 7 with
  | 0 => 3
  | 1 => 1
  | 2 => 4
  | 3 => 0
  | 4 => 6
  | 5 => 5
  | _ => 2

/-- Expected sync tone at a frame position; data positions have no fixed tone. -/
def ft8SyncToneAt (position : Nat) : Option FT8Tone :=
  if position < 7 then
    some (ft8CostasTone position)
  else if 36 ≤ position ∧ position < 43 then
    some (ft8CostasTone (position - 36))
  else if 72 ≤ position ∧ position < 79 then
    some (ft8CostasTone (position - 72))
  else
    none

/-- The parser tracks how many of the 79 channel symbols have been consumed. -/
inductive FT8ParserState where
  | reading (position : Fin 80)
  | invalid
  deriving DecidableEq

/-- Consume one tone, checking the Costas sync values and rejecting overlong frames. -/
def ft8ParserStep : FT8ParserState → FT8Tone → FT8ParserState
  | .invalid, _ => .invalid
  | .reading position, tone =>
    if h : position.val < 79 then
      match ft8SyncToneAt position.val with
      | none => .reading ⟨position.val + 1, by omega⟩
      | some expected =>
        if tone = expected then .reading ⟨position.val + 1, by omega⟩ else .invalid
    else
      .invalid

/-- All states are enumerated explicitly to satisfy the finite-state interface. -/
def ft8ParserStates : List FT8ParserState :=
  (List.range 80).map (fun position =>
    FT8ParserState.reading ⟨position % 80, Nat.mod_lt _ (by omega)⟩) ++ [.invalid]

/-- DFA recognizing one 79-symbol FT8 frame with the standard sync blocks. -/
def ft8DFA : DFA FT8Tone :=
  { State := FT8ParserState
    states := ft8ParserStates
    states_complete := by
      intro state
      cases state with
      | invalid => simp [ft8ParserStates]
      | reading position =>
          rw [ft8ParserStates, List.mem_append]
          left
          rw [List.mem_map]
          refine ⟨position.val, List.mem_range.mpr position.isLt, ?_⟩
          congr 1
          apply Fin.ext
          simp [Nat.mod_eq_of_lt position.isLt]
    start := .reading ⟨0, by omega⟩
    transition := ft8ParserStep
    accepting := fun state =>
      match state with
      | .reading position => decide (position.val = 79)
      | .invalid => false }

/-- A concrete frame: the required Costas tones and tone 0 in each data slot. -/
def ft8ExampleFrame : List FT8Tone :=
  List.ofFn (fun position : Fin 79 =>
    (ft8SyncToneAt position.val).getD 0)

/-- The example frame is accepted by the FT8 frame parser. -/
theorem ft8ExampleFrame_accepted : ft8DFA.accepts ft8ExampleFrame := by
  unfold DFA.accepts ft8DFA
  decide +kernel

/-- A one-frame FT8 trace used to instantiate the Radio Amateur Lemma. --/
def ft8ExampleQSO : List (List FT8Tone) := [ft8ExampleFrame]

/-- The FT8 parser and example trace satisfy the Radio Amateur Lemma. --/
theorem ft8_satisfies_radio_amateur_lemma :
    radioAmateurLemma ft8DFA ft8ExampleQSO := by
  exact radioAmateurLemma_holds ft8DFA ft8ExampleQSO
