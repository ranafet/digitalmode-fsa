# Proof for Ran's Lemma
> Any digital mode QSO can be parsed with a deterministic finite automaton.

A small Lean 4 project formalizing deterministic finite automata (DFAs) and proving that a language of valid Morse-symbol conversations is regular.

## What’s included

- `DFA α` represents a deterministic finite automaton over an alphabet `α`. Its states come with an explicit list and a proof that the list contains every state.
- `runAux`, `DFA.runFrom`, and `DFA.run` define how an automaton processes a list of symbols; `DFA.accepts` defines acceptance.
- `IsRegular` expresses that a language of lists is recognized by some DFA.
- `MorseConversation` describes nonempty sequences of dits and dahs, with single character or word separators between code runs. Leading, trailing, or consecutive separators are rejected.
- `morseConversationDFA` is a DFA for this language. The theorem `morse_conversations_regular` proves that the language is regular, and `morseConversation_correct` establishes that the DFA accepts exactly the valid conversations.
- `FT8Tone` represents the eight 3-bit FT8 channel tones. `ft8DFA` checks the 79-symbol frame length and the three standard 7-tone Costas sync blocks; `ft8ExampleFrame_accepted` verifies an example frame. The parser models framing and synchronization, not FT8 payload coding or decoding.
- `radioAmateurLemma` is generic over the symbol alphabet. `ft8_satisfies_radio_amateur_lemma` instantiates it for the FT8 parser and a one-frame trace; the model does not encode QSO-level message semantics.

## Project layout

- `CwIsFinite/DFA.lean` — generic DFA structure and execution/acceptance definitions.
- `CwIsFinite/MorseSymbol.lean` — Morse symbols, the conversation language, its DFA, and correctness/regularity proofs.
- `CwIsFinite/RadioAmateurLemma.lean` — the alphabet-generic Radio Amateur Lemma.
- `CwIsFinite/FT8.lean` — the FT8 tone alphabet, frame parser DFA, example frame, and lemma instance.
- `CwIsFinite.lean` — library root importing the project modules.
- `Main.lean` — executable root.
- `lakefile.toml` — Lake library and executable configuration.

## Requirements

Install Lean 4 with [elan](https://github.com/leanprover/elan). The project pins Lean `v4.36.0` in `lean-toolchain`; Lake is included with the Lean toolchain.

## Build

From the project root, build the library and executable with:

```sh
lake build
```

The project currently has no external Lake dependencies. The executable target is a minimal entry point; the formalization is in the `CwIsFinite` library.
