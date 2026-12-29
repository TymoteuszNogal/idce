# Publikacja strony IDCE v106 na GitHub Pages

Ten katalog (`site/`) zawiera gotową, statyczną stronę projektu kosmologicznego **IDCE v106** (*Information-Driven Cyclic Evolution*) autorstwa **Tymoteusza Nogala**. Wszystkie zasoby (style, skrypt, ryciny SVG v101–v106, lokalna kopia KaTeX wraz z fontami oraz pliki PDF w katalogu `pdf/`) są osadzone lokalnie i korzystają wyłącznie ze ścieżek względnych. Strona działa zarówno na domenie `https://tymeeekkkk.github.io/idce/`, jak i w lokalnym podglądzie bez dostępu do sieci.

Plik `.nojekyll` wyłącza przetwarzanie przez Jekylla, dzięki czemu wszystkie pliki i katalogi są serwowane bez zmian.

## Krok 1: Utworzenie repozytorium na GitHubie

1. Zaloguj się na GitHubie i utwórz nowe, publiczne repozytorium (np. `idce-v101`).
2. Nie dodawaj plików `README`, `.gitignore` ani licencji przy tworzeniu, aby historia była czysta.

## Krok 2: Wysłanie zawartości katalogu `site/` do repozytorium

Uruchom poniższe polecenia w PowerShellu, w katalogu `o:\IDCE_v101_zrodla\site`:

```powershell
cd o:\IDCE_v101_zrodla\site
git init
git add .
git commit -m "Publikacja strony IDCE v101"
git branch -M main
git remote add origin https://github.com/<TWOJA_NAZWA>/<TWOJE_REPO>.git
git push -u origin main
```

Jeśli chcesz zachować cały projekt źródłowy w jednym repozytorium, umieść zawartość `site/` w gałęzi `gh-pages` albo w katalogu `docs/` na gałęzi `main` i wybierz odpowiedni folder w ustawieniach GitHub Pages.

## Krok 3: Włączenie GitHub Pages

1. Otwórz repozytorium na GitHubie i przejdź do zakładki **Settings**.
2. W menu po lewej stronie wybierz **Pages**.
3. W sekcji **Build and deployment** jako źródło (**Source**) ustaw **Deploy from a branch**.
4. Wybierz gałąź `main` oraz katalog `/ (root)` (lub `/docs`, jeśli tam skopiowano pliki).
5. Kliknij **Save**.

Po kilkudziesięciu sekundach strona będzie dostępna pod adresem:

`https://<TWOJA_NAZWA>.github.io/<TWOJE_REPO>/`

## Lokalny podgląd przed publikacją

Najprościej uruchomić lokalny serwer HTTP w katalogu `site/`:

```powershell
cd o:\IDCE_v101_zrodla\site
python -m http.server 8000
```

Następnie otwórz w przeglądarce `http://localhost:8000/`.
